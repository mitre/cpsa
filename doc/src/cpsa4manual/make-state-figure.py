"""Build an annotated native-state visualization from open-closed.scm.

Repository-only maintainer tool; excluded from release source and installed data.

Default CPSA search; requires cpsa4, cpsa4graph, rsvg-convert, Ghostscript,
and the adjacent make-ns-figures.py layout helpers. No Cabal commands.
"""
import argparse
import copy
import importlib.util
from pathlib import Path
import subprocess
import tempfile
import xml.etree.ElementTree as ET

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("ns_figure_helpers", HERE/"make-ns-figures.py")
layout = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(layout)
SVG, HTML = layout.SVG, layout.HTML


def arrow(root, x, y, color, dashed=False):
    attrs = dict(x1=x, y1=y, x2=x+24, y2=y, stroke=color, stroke_width=1.1)
    if dashed:
        attrs["stroke_dasharray"] = "6,2.4"
    layout.el(root, "line", **attrs)
    layout.el(root, "path", d=f"M {x+20} {y-4} L {x+24} {y} L {x+20} {y+4}",
              fill="none", stroke="black", stroke_width=1.1)


def build(bin_dir, out):
    def tool(name):
        return str(bin_dir/name) if bin_dir else name
    with tempfile.TemporaryDirectory(prefix="cpsa-state-figure-") as tmp:
        tmp = Path(tmp)
        subprocess.run([tool("cpsa4"), "-o", str(tmp/"open-closed.tst"), "open-closed.scm"],
                       cwd=HERE.parent.parent/"examples", check=True, timeout=120)
        subprocess.run([tool("cpsa4graph"), "-o", str(tmp/"open-closed.xhtml"),
                        str(tmp/"open-closed.tst")], check=True, timeout=60)
        nodes = list(ET.parse(tmp/"open-closed.xhtml").getroot().find(f"{{{HTML}}}body"))
        i = next(i for i, e in enumerate(nodes) if e.get("id") == "k6")
        head = nodes[i]
        native = nodes[i+1].find(f"{{{SVG}}}svg")
        listing = nodes[i+2].text
        required = ["(defstrand dev-pass 4", "(defstrand dev-up 5",
                    "(defstrand owner-power-dev 1", "(parent 5)",
                    "(unrealized (0 1))", "(leads-to ((1 3) (0 0)))",
                    "(precedes ((1 4) (0 0)) ((2 0) (1 0)))"]
        if not all(s in listing for s in required) or "(shape)" in listing:
            raise ValueError("State example changed; review annotation and prose")
        colors = [c.get("style", "black") for c in native.iter(f"{{{SVG}}}circle")]
        if len(colors) != 10 or colors.count("fill: orange;") != 1:
            raise ValueError("State example event colors changed")
        for color in ["lightsteelblue", "gray"]:
            if not any(f"fill: {color};" == s for s in colors):
                raise ValueError("Missing state-node color: "+color)
        paths = [p.get("style", "") for p in native.findall(f"{{{SVG}}}path")]
        if not any("stroke: blue;" in s for s in paths):
            raise ValueError("Missing native leads-to arrow")
        if not any("stroke: black;" in s and "stroke-dasharray" in s for s in paths):
            raise ValueError("Missing native non-state-flow ordering")

        root = layout.canvas(480, 505)
        layout.header(root, head, 12, 20)
        group = layout.el(root, "g", transform="translate(12,40) scale(0.65)")
        # Add right-hand viewport space for the long owner role label.
        # Node positions, paths and all native text remain unchanged.
        native = copy.deepcopy(native)
        x, y, width, height = map(float, native.get("viewBox").split())
        native.set("viewBox", f"{x} {y} {width+20} {height}")
        layout.diagram(group, native, 0, 0)
        layout.text(root, 220, 22, "State events and orderings", size=13, font_weight="bold")
        layout.text(root, 220, 41, "Node indices: (strand event), from zero.", size=10)
        layout.text(root, 220, 56, "Strands 0-2 run from left to right.", size=10)

        def event(y, color, title, code, explanation):
            layout.el(root, "circle", cx=226, cy=y, r=5, fill=color)
            layout.text(root, 238, y+4, title, size=11, font_weight="bold")
            layout.text(root, 238, y+20, code, size=9.5, font_family="monospace")
            layout.text(root, 238, y+35, explanation, size=10)
        event(78, "lightsteelblue", "Explained load", "(0 0): device-key state",
              "Reads the value written at (1 3).")
        event(143, "gray", "Store", "(1 3): device-key state",
              "Writes a value into location lk.")
        event(208, "orange", "Unrealized load", "(0 1): opened-door state",
              "Not yet explained at this search step.")

        arrow(root, 222, 275, "blue")
        layout.text(root, 252, 279, "State flow (leads-to)", size=11, font_weight="bold")
        layout.text(root, 238, 296, "(1 3) to (0 0)", size=9.5, font_family="monospace")
        layout.text(root, 238, 311, "The stored value supplies the load.", size=10)
        arrow(root, 222, 341, "black", dashed=True)
        layout.text(root, 252, 345, "Other precedence", size=11, font_weight="bold")
        layout.text(root, 238, 362, "(1 4) to (0 0)", size=9.5, font_family="monospace")
        layout.text(root, 238, 378, "Critical-section order, not state flow.", size=10)
        layout.text(root, 238, 393, "Solid black edge: message precedence.", size=10)
        layout.el(root, "circle", cx=226, cy=421, r=4, fill="black")
        layout.el(root, "circle", cx=242, cy=421, r=4, fill="blue")
        layout.text(root, 254, 425, "Ordinary message events", size=10.5, font_weight="bold")
        layout.text(root, 238, 440, "Black send; blue explained receive.", size=10)
        layout.el(root, "line", x1=226, y1=455, x2=226, y2=477,
                  stroke="gray", stroke_width=1.1)
        layout.text(root, 238, 462, "Strand order", size=11, font_weight="bold")
        layout.text(root, 238, 477, "Earlier events are above later ones.", size=10)
        layout.write_assets(root, out, "state_visual_elements")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path)
    parser.add_argument("--output-dir", type=Path, default=HERE)
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)
    build(args.bin_dir, args.output_dir)
