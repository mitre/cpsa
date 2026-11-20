"""Regenerate Kerberos tutorial figures from a default CPSA analysis.

Repository-only maintainer tool; excluded from release source and installed data.

Requires cpsa4, cpsa4graph, rsvg-convert and Ghostscript, without Cabal.
The adjacent make-ns-figures.py supplies shared figure-layout functions.
"""
import argparse
import importlib.util
from pathlib import Path
import subprocess
import tempfile
import xml.etree.ElementTree as ET

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("ns_figure_helpers", HERE/"make-ns-figures.py")
layout = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(layout)
SVG = layout.SVG
HTML = layout.HTML


def build(bin_dir, out):
    def tool(name):
        return str(bin_dir/name) if bin_dir else name

    with tempfile.TemporaryDirectory(prefix="cpsa-kerberos-figures-") as tmp:
        tmp = Path(tmp)
        subprocess.run([tool("cpsa4"), "-o", str(tmp/"kerb.tst"), "kerb.scm"],
                       cwd=HERE.parent.parent/"examples", check=True, timeout=60)
        subprocess.run([tool("cpsa4graph"), "-o", str(tmp/"kerb.xhtml"), str(tmp/"kerb.tst")],
                       check=True, timeout=60)
        nodes = list(ET.parse(tmp/"kerb.xhtml").getroot().find(f"{{{HTML}}}body"))
        entries = {}
        for i, node in enumerate(nodes):
            if node.get("id") in ["k3", "k4", "k7"]:
                entries[node.get("id")] = (node, nodes[i+1].find(f"{{{SVG}}}svg"),
                                            nodes[i+2].text)
        if set(entries) != {"k3", "k4", "k7"}:
            raise ValueError("Kerberos labels changed; review figures and prose")
        for item, listeners, events in [(3, 1, 7), (4, 2, 9), (7, 1, 7)]:
            head, native, listing = entries[f"k{item}"]
            if item == 3:
                required = ["(parent 2)", "(unrealized (1 0))", "(displaced 3 2 keyserv 2)"]
            elif item == 4:
                required = ["(parent 3)", "(deflistener k)", "(unrealized (3 0))", "(dead)"]
            else:
                required = ["(parent 6)", "(realized)", "(shape)", "(ticket mesg)", "(b b-0)"]
            if not all(s in listing for s in required) or listing.count("(deflistener") != listeners:
                raise ValueError(f"Kerberos item {item} result changed")
            if len(native.findall(f".//{{{SVG}}}circle")) != events:
                raise ValueError(f"Kerberos item {item} event count changed")
            red = [g for g in native.findall(f"{{{SVG}}}g")
                   if g.find(f"{{{SVG}}}circle") is not None and
                   "red" in g.find(f"{{{SVG}}}circle").get("style", "")]
            if item == 3 and (len(red) != 1 or red[0].find(f"{{{SVG}}}title").text != "m"):
                raise ValueError("Item 3's red node is no longer the message listener")
            if item == 4 and (len(red) != 1 or red[0].find(f"{{{SVG}}}title").text != "k"):
                raise ValueError("Dead item's red node is no longer the key listener")
            if item == 7 and red:
                raise ValueError("Attack shape has an unexplained reception")
            _, _, w, h = map(float, native.get("viewBox").split())
            lines = listing.splitlines()
            scale = 0.75
            width = max(420, max(map(len, lines))*6.2+24)
            code_y = 32+h*scale+22
            operation_lines = None
            if item == 3:
                first = next(i for i, line in enumerate(lines) if line.startswith("  (operation "))
                balance = 0
                for last in range(first, len(lines)):
                    balance += lines[last].count("(") - lines[last].count(")")
                    if balance == 0:
                        break
                if balance:
                    raise ValueError("Unbalanced highlighted operation")
                operation_lines = (first, last)
            root = layout.canvas(width, code_y+12*len(lines)+8+(12 if item == 3 else 0))
            dx = (width-w*scale)/2
            layout.header(root, head, dx, 18)
            group = layout.el(root, "g", transform=f"translate({dx},32) scale({scale})")
            layout.diagram(group, native, 0, 0)
            if operation_lines:
                first, last = operation_lines
                highlight_y = code_y+first*12+6-11
                highlight_w = max(map(len, lines[first:last+1]))*6.2
                layout.el(root, "rect", x=18, y=highlight_y,
                          width=highlight_w, height=(last-first)*12+16,
                          rx=7, ry=7, fill="none", stroke="black", stroke_width="1.1")
            for i, line in enumerate(lines):
                extra = 0
                if operation_lines:
                    first, last = operation_lines
                    extra = (6 if i >= first else 0)+(6 if i > last else 0)
                layout.text(root, 12, code_y+i*12+extra, line, size=10, font_family="monospace",
                            **{"{http://www.w3.org/XML/1998/namespace}space": "preserve"})
            name = "kerb_skel3_operation_circled" if item == 3 else f"kerb_skel{item}"
            layout.write_assets(root, out, name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path)
    parser.add_argument("--output-dir", type=Path, default=HERE)
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)
    build(args.bin_dir, args.output_dir)
