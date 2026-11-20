"""Build the door-disclosure figures from current CPSA graph output.

Repository-only maintainer tool; excluded from release source and installed data.

Run from any directory, with cpsa4, cpsa4graph, rsvg-convert, and gs on PATH:
    python3 doc/src/cpsa4manual/make-shape-figures.py
Use --bin-dir to select an isolated CPSA build. No Cabal commands are used.
"""

import argparse
import copy
from pathlib import Path
import subprocess
import tempfile
import xml.etree.ElementTree as ET


SVG = "http://www.w3.org/2000/svg"
XHTML = "http://www.w3.org/1999/xhtml"
ET.register_namespace("", SVG)


def element(parent, tag, **attrs):
    return ET.SubElement(parent, f"{{{SVG}}}{tag}",
                         {k.replace("_", "-"): str(v) for k, v in attrs.items()})


def text(parent, x, y, value, size=11, **attrs):
    element(parent, "text", x=x, y=y, font_size=size, **attrs).text = value


def panel(root, diagram, x, label, status, listener=False, extra_door=False):
    # Preserve CPSA's diagram geometry, node colors, and ordering arrows.
    # Common scale keeps corresponding strands the same size in both panels.
    text(root, x + 112, 18, label, font_weight="bold", text_anchor="middle")
    text(root, x + 112, 35, status, size=10, text_anchor="middle")
    group = element(root, "g", transform=f"translate({x},40) scale(0.8)")
    diagram = copy.deepcopy(diagram)
    diagram.set("x", "0")
    diagram.set("y", "0")
    # Nested SVG dimensions must use the parent's coordinate units, not pt.
    _, _, width, height = diagram.get("viewBox").split()
    diagram.set("width", width)
    diagram.set("height", height)
    # Each panel needs its own arrow marker ID.
    for e in diagram.iter():
        for key, value in list(e.attrib.items()):
            if key == "id":
                e.set(key, value + "-" + label[-1])
            elif "url(#arrow)" in value:
                e.set(key, value.replace("url(#arrow)", f"url(#arrow-{label[-1]})"))
    # Native title is replaced by the item heading above.
    for e in list(diagram):
        if e.tag == f"{{{SVG}}}text" and (e.text or "").startswith("door-disclosure"):
            diagram.remove(e)
    group.append(diagram)
    # Add the listener label CPSA omits and explicit strand indices for maps.
    roles = [(39.960, "0: person")]
    if listener:
        roles += [(139.920, "1: listener"), (239.880, "2: squealer")]
    elif extra_door:
        roles += [(139.920, "1: door"), (239.880, "2: squealer")]
    else:
        roles += [(139.920, "1: squealer")]
    # Replace existing role labels, retaining their parameter tooltips.
    for e in diagram.iter(f"{{{SVG}}}text"):
        if e.text in {"person", "door", "squealer"}:
            e.text = dict(roles)[float(e.get("x"))]
    if listener:
        text(diagram, 139.920, 77.460, "1: listener", size=12, text_anchor="middle")


def build_figure(diagrams, out, name, left, lines):
    root = ET.Element(f"{{{SVG}}}svg", {
        "width": "480pt", "height": "405pt", "viewBox": "0 0 480 405",
        "font-family": "serif", "font-size": "11"})
    element(root, "rect", width=480, height=405, fill="white")
    panel(root, diagrams[left], 6, f"Item {left}",
          "Realized; not a shape", listener=left == 5, extra_door=left == 4)
    panel(root, diagrams[6], 320, "Item 6", "Realized; shape")
    # The arrow describes the derivation/seen-child link, not the homomorphism.
    text(root, 267, 160, "child" if left == 5 else "seen child",
         size=10, text_anchor="middle")
    element(root, "path", d="M 244 174 L 296 174 M 289 170 L 296 174 L 289 178",
            stroke="black", fill="none", stroke_width=1)
    for i, line in enumerate(lines):
        text(root, 12, 365 + 16 * i, line, size=10, font_family="monospace")
    svg = out / (name + ".svg")
    ET.ElementTree(root).write(svg, encoding="utf-8", xml_declaration=True)
    subprocess.run(["rsvg-convert", "--format=pdf", "--output", str(out / (name + ".pdf")),
                    str(svg)], check=True)
    subprocess.run(["gs", "-q", "-dBATCH", "-dNOPAUSE", "-sDEVICE=eps2write",
                    "-sOutputFile=" + str(out / (name + ".eps")),
                    str(out / (name + ".pdf"))], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path)
    parser.add_argument("--output-dir", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    source = here.parents[1] / "examples" / "door-disclosure.scm"
    out = args.output_dir.resolve()
    out.mkdir(parents=True, exist_ok=True)

    def tool(name):
        return str(args.bin_dir.resolve() / name) if args.bin_dir else name

    with tempfile.TemporaryDirectory(prefix="cpsa-shape-figures-") as tmp:
        analysis = Path(tmp) / "door-disclosure.txt"
        graph = Path(tmp) / "door-disclosure.xhtml"
        subprocess.run([tool("cpsa4"), "-o", str(analysis), str(source)],
                       check=True, timeout=60)
        subprocess.run([tool("cpsa4graph"), "-o", str(graph), str(analysis)],
                       check=True, timeout=60)
        body = ET.parse(graph).find(f"{{{XHTML}}}body")
        children = list(body)
        diagrams = {}
        listings = {}
        for i, child in enumerate(children):
            for label in (4, 5, 6):
                if child.get("id") == f"k{label}":
                    diagrams[label] = children[i + 1].find(f"{{{SVG}}}svg")
                    listings[label] = children[i + 2].text
        # Refuse to label changed analysis results with stale explanations.
        expected = {4: ["(seen-ops (6 (homomorphism-check 0 2)))"],
                    5: ["(deflistener k)", "(realized)"],
                    6: ["(operation generalization deleted (1 0))", "(shape)"]}
        for label, fragments in expected.items():
            if not all(s in listings[label] for s in fragments):
                raise RuntimeError(f"Item {label} changed; review figure semantics")
        build_figure(diagrams, out, "door_listener_deletion", 5,
                     ["Item 6: (operation generalization deleted (1 0))",
                      "        (strand-map 0 2)"])
        build_figure(diagrams, out, "door_shape_comparison", 4,
                     ["Item 4: (seen 6)",
                      "        (seen-ops (6 (homomorphism-check 0 2)))"])


if __name__ == "__main__":
    main()
