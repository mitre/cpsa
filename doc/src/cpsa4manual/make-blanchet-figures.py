"""Regenerate Blanchet tutorial figures from a default CPSA analysis.

Repository-only maintainer tool; excluded from release source and installed data.

Requires cpsa4, cpsa4graph, rsvg-convert and Ghostscript, without Cabal.
The adjacent make-ns-figures.py supplies the shared figure-layout functions.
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

    with tempfile.TemporaryDirectory(prefix="cpsa-blanchet-figures-") as tmp:
        tmp = Path(tmp)
        # No search, formatting or runtime overrides: exactly the default run.
        subprocess.run([tool("cpsa4"), "-o", str(tmp/"blanchet.tst"), "blanchet.scm"],
                       cwd=HERE.parent.parent/"examples", check=True, timeout=60)
        subprocess.run([tool("cpsa4graph"), "-o", str(tmp/"blanchet.xhtml"),
                        str(tmp/"blanchet.tst")], check=True, timeout=60)
        body = ET.parse(tmp/"blanchet.xhtml").getroot().find(f"{{{HTML}}}body")
        nodes = list(body)
        entries = {}
        for i, node in enumerate(nodes):
            ident = node.get("id", "")
            if ident in ["t6", "k13"]:
                entries[ident] = (node, nodes[i+1].find(f"{{{SVG}}}svg"),
                                  nodes[i+2].text if ident == "k13" else None)
        if set(entries) != {"t6", "k13"}:
            raise ValueError("Blanchet labels changed; review figures and prose")
        head, native, _ = entries["t6"]
        labels = native.findall(f"{{{SVG}}}text")
        if {e.text for e in labels} != {"6", "7", "8", "9", "10"}:
            raise ValueError("Blanchet secrecy tree changed")
        if not all("fill: red;" in e.get("style", "") for e in labels):
            raise ValueError("Blanchet initiator secrecy result changed")
        _, _, w, h = map(float, native.get("viewBox").split())
        root = layout.canvas(w+24, h+74)
        layout.header(root, head, 12, 18)
        layout.diagram(root, native, 12, 32)
        layout.text(root, 12, h+55, "Red labels: dead skeletons.", size=10)
        layout.write_assets(root, out, "blanchet_tree6")

        head, native, listing = entries["k13"]
        required = ["(label 13)", "(parent 12)", "(realized)", "(shape)",
                    "(defstrand resp 2", "(deflistener d)", "(defstrand init 1",
                    "(b b-0)", "(non-orig (invk a) (invk b))"]
        if not all(s in listing for s in required):
            raise ValueError("Blanchet responder shape changed")
        if len(native.findall(f".//{{{SVG}}}circle")) != 5:
            raise ValueError("Blanchet shape no longer has five events")
        _, _, w, h = map(float, native.get("viewBox").split())
        lines = listing.splitlines()
        width = max(420, max(map(len, lines))*6.2+24)
        code_y = 32+h+22
        root = layout.canvas(width, code_y+12*len(lines)+8)
        dx = (width-w)/2
        layout.header(root, head, dx, 18)
        layout.diagram(root, native, dx, 32)
        for i, line in enumerate(lines):
            layout.text(root, 12, code_y+i*12, line, size=10, font_family="monospace",
                        **{"{http://www.w3.org/XML/1998/namespace}space": "preserve"})
        layout.write_assets(root, out, "blanchet_skel13")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path)
    parser.add_argument("--output-dir", type=Path, default=HERE)
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)
    build(args.bin_dir, args.output_dir)
