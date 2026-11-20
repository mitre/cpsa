"""Regenerate the channel-Yahalom diagrams from default CPSA output.

Repository-only maintainer tool; excluded from release source and installed data.

Requires cpsa4, cpsa4graph, rsvg-convert, Ghostscript, and make-ns-figures.py.
Also writes high-resolution PNG fallbacks alongside PDF/EPS/SVG vector assets.
"""
import argparse
import copy
import importlib.util
from pathlib import Path
import re
import subprocess
import tempfile
import xml.etree.ElementTree as ET

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("ns_figure_helpers", HERE/"make-ns-figures.py")
layout = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(layout)
SVG, HTML = layout.SVG, layout.HTML


def build(bin_dir, out):
    def tool(name):
        return str(bin_dir/name) if bin_dir else name
    cases = [
        ("chan-yahalom-role-decl", 4, 2, 10, "yahalom_ch_resp_pov", ["(auth ch2 ch3)", "(conf ch2 ch3)"]),
        ("chan-yahalom", 1, 0, 7, "yahalom_q_resp_pov1", ["(auth ch2)"])]
    with tempfile.TemporaryDirectory(prefix="cpsa-yahalom-figures-") as tmp:
        tmp = Path(tmp)
        for stem, item, parent, events, name, assumptions in cases:
            subprocess.run([tool("cpsa4"), "-o", str(tmp/(stem+".tst")), stem+".scm"],
                           cwd=HERE.parent.parent/"examples", check=True, timeout=60)
            subprocess.run([tool("cpsa4graph"), "-o", str(tmp/(stem+".xhtml")),
                            str(tmp/(stem+".tst"))], check=True, timeout=60)
            nodes = list(ET.parse(tmp/(stem+".xhtml")).getroot().find(f"{{{HTML}}}body"))
            idx = next(i for i, e in enumerate(nodes) if e.get("id") == f"k{item}")
            head = nodes[idx]
            native = nodes[idx+1].find(f"{{{SVG}}}svg")
            listing = nodes[idx+2].text
            required = [f"(parent {parent})", "(shape)", "(realized)"] + assumptions
            if not all(x in listing for x in required):
                raise ValueError(f"{stem} shape or assumptions changed")
            if len(native.findall(f".//{{{SVG}}}circle")) != events:
                raise ValueError(f"{stem} event count changed")
            if any("red" in c.get("style", "") for c in native.iter(f"{{{SVG}}}circle")):
                raise ValueError(f"{stem} has an unexplained reception")
            declarations = re.findall(r"^  (\((?:auth|conf) [^\n]+\))$", listing, re.M)
            if set(declarations) != set(assumptions):
                raise ValueError(f"{stem} channel assumptions changed")
            _, _, w, h = map(float, native.get("viewBox").split())
            root = layout.canvas(w+24, h+50+24*len(assumptions))
            layout.header(root, head, 12, 22)
            # Larger labels retain legibility in the manual's side-by-side figures.
            root.find(f"{{{SVG}}}text").set("font-size", "18")
            native = copy.deepcopy(native)
            native.set("font-size", "18")
            layout.diagram(root, native, 12, 38)
            for i, declaration in enumerate(assumptions):
                layout.text(root, 12, h+62+i*24, declaration, size=18, font_family="monospace")
            layout.write_assets(root, out, name)
            subprocess.run(["rsvg-convert", "--format=png", "--dpi-x=300", "--dpi-y=300",
                            "--output", str(out/(name+".png")), str(out/(name+".svg"))],
                           check=True, timeout=60)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path)
    parser.add_argument("--output-dir", type=Path, default=HERE)
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)
    build(args.bin_dir, args.output_dir)
