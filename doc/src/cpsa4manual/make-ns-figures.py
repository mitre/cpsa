"""Regenerate the NS tutorial figures from analyzer and graph output.

Repository-only maintainer tool; excluded from release source and installed data.

Run from any directory; use --bin-dir for an isolated direct-GHC build.
Requires cpsa4, cpsa4graph, rsvg-convert and Ghostscript, without Cabal.
"""
import argparse
import copy
from pathlib import Path
import subprocess
import tempfile
import xml.etree.ElementTree as ET

SVG = "http://www.w3.org/2000/svg"
HTML = "http://www.w3.org/1999/xhtml"
ET.register_namespace("", SVG)


def el(parent, tag, **attrs):
    return ET.SubElement(parent, f"{{{SVG}}}{tag}",
                         {k.replace("_", "-"): str(v) for k, v in attrs.items()})


def text(parent, x, y, value, size=11, **attrs):
    e = el(parent, "text", x=x, y=y, font_size=size, **attrs)
    e.text = value
    return e


def canvas(width, height):
    root = ET.Element(f"{{{SVG}}}svg", {
        "width": f"{width}pt", "height": f"{height}pt",
        "viewBox": f"0 0 {width} {height}",
        "font-family": "serif", "font-size": "12"})
    el(root, "rect", width=width, height=height, fill="white")
    return root


def header(root, p, x, y):
    e = text(root, x, y, p.text or "", size=12)
    e.set("{http://www.w3.org/XML/1998/namespace}space", "preserve")
    for child in p:
        span = el(e, "tspan", fill="blue", text_decoration="underline")
        span.text = "".join(child.itertext())
        tail = el(e, "tspan", fill="black", text_decoration="none")
        tail.text = child.tail or ""


def diagram(root, source, x, y):
    e = copy.deepcopy(source)
    _, _, width, height = e.get("viewBox").split()
    e.set("x", str(x)); e.set("y", str(y))
    e.set("width", width); e.set("height", height)
    for child in e.iter():
        child.attrib.pop("onclick", None)
    root.append(e)
    el(root, "rect", x=x, y=y, width=width, height=height,
       fill="none", stroke="black", stroke_width="0.6")
    return float(width), float(height)


def callout(root, value, x, y, box_x, box_y, cursor="pointer"):
    # Display the graph tool's actual hover title, rather than invented text.
    width = len(value) * 5.45 + 12
    if cursor == "text":
        el(root, "path", d=f"M {x-2} {y} h 4 M {x} {y} v 13 M {x-2} {y+13} h 4",
           fill="none", stroke="black", stroke_width="0.7")
    else:
        el(root, "path", d=f"M {x} {y} l 0 18 l 5 -5 l 4 9 l 4 -2 l -4 -9 l 7 0 z",
           fill="white", stroke="black", stroke_width="0.7")
    el(root, "rect", x=box_x, y=box_y, width=width, height=21,
       fill="#ffffe8", stroke="#777", stroke_width="0.5")
    text(root, box_x+6, box_y+14, value, size=9, font_family="monospace")


def write_assets(root, out, name):
    svg = out / (name + ".svg")
    ET.ElementTree(root).write(svg, encoding="unicode", xml_declaration=True)
    subprocess.run(["rsvg-convert", "--format=pdf", "--output", str(out/(name+".pdf")),
                    str(svg)], check=True, timeout=60)
    subprocess.run(["gs", "-q", "-dSAFER", "-dBATCH", "-dNOPAUSE", "-dEPSCrop",
                    "-sDEVICE=eps2write", "-sOutputFile="+str(out/(name+".eps")),
                    str(out/(name+".pdf"))], check=True, timeout=60)


def build(bin_dir, out):
    here = Path(__file__).resolve().parent
    examples = here.parent.parent / "examples"
    def tool(name):
        return str(bin_dir/name) if bin_dir else name
    with tempfile.TemporaryDirectory(prefix="cpsa-ns-figures-") as tmp:
        tmp = Path(tmp)
        subprocess.run([tool("cpsa4"), "-m", "60", "-o", str(tmp/"ns.tst"),
                        "ns.scm", "+RTS", "-M512m", "-N2", "-RTS"],
                       cwd=examples, check=True, timeout=60)
        subprocess.run([tool("cpsa4graph"), "-o", str(tmp/"ns.xhtml"), str(tmp/"ns.tst")],
                       check=True, timeout=60)
        body = ET.parse(tmp/"ns.xhtml").getroot().find(f"{{{HTML}}}body")
        nodes = list(body)
        entries = {}
        for i, e in enumerate(nodes):
            ident = e.get("id", "")
            if ident.startswith(("t", "k")) and ident != "top":
                svg = nodes[i+1].find(f"{{{SVG}}}svg")
                entries[ident] = (e, svg, nodes[i+2].text if ident.startswith("k") else None)
        top = next(e for e in nodes if e.get("id") == "top")
        if [e.text for e in top] != ["0", "6"]:
            raise ValueError("NS tree roots changed; review the figures and prose")
        if "Children:" not in "".join(entries["k1"][0].itertext()):
            raise ValueError("NS item 1 no longer branches")
        if [e.text for e in entries["k1"][0]][-2:] != ["2", "3"]:
            raise ValueError("NS item 1 children changed")
        for n in [2, 7]:
            if "(shape)" not in entries[f"k{n}"][2]:
                raise ValueError(f"NS item {n} is no longer a shape")
        for n in [4, 5]:
            if "(realized)" not in entries[f"k{n}"][2] or "(seen 2)" not in entries[f"k{n}"][2]:
                raise ValueError(f"NS item {n} is no longer covered by shape 2")
        if "(unrealized (0 1))" not in entries["k1"][2]:
            raise ValueError("NS item 1 unrealized reception changed")
        if "(b b-0)" not in entries["k7"][2]:
            raise ValueError("NS responder attack changed")

        native_tree = entries["t0"][1]
        _, _, w, h = map(float, native_tree.get("viewBox").split())
        root = canvas(w+24, h+68)
        header(root, top, 12, 17)
        header(root, entries["t0"][0], 12, 42)
        diagram(root, native_tree, 12, 56)
        write_assets(root, out, "ns_search_tree")

        width = 420
        for item, name in [(1, "ns_skel1_cursor"), (2, "ns_skel2_cursor"), (7, "ns_skel4")]:
            head, native, listing = entries[f"k{item}"]
            _, _, w, h = map(float, native.get("viewBox").split())
            lines = listing.splitlines()
            code_y = 32+h+22
            root = canvas(width, code_y+12*len(lines)+8)
            dx = (width-w)/2
            header(root, head, dx, 18)
            diagram(root, native, dx, 32)
            if item == 1:
                node = next(g for g in native.findall(f"{{{SVG}}}g")
                            if g.find(f"{{{SVG}}}circle") is not None and
                            "red" in g.find(f"{{{SVG}}}circle").get("style", ""))
                circle = node.find(f"{{{SVG}}}circle")
                value = node.find(f"{{{SVG}}}title").text
                if value != "(enc n1 n2 (pubk a))":
                    raise ValueError("NS item 1 hover term changed")
                x, y = dx+float(circle.get("cx")), 32+float(circle.get("cy"))
                callout(root, value, x+3, y+3, x+12, y+23)
            if item == 2:
                role = next(g for g in native.findall(f"{{{SVG}}}g")
                            if g.find(f"{{{SVG}}}text") is not None and
                            g.find(f"{{{SVG}}}text").text == "resp")
                title = role.find(f"{{{SVG}}}title").text
                if title != "((n2 n2) (n1 n1) (b b) (a a))":
                    raise ValueError("NS responder parameter callout changed")
                label = role.find(f"{{{SVG}}}text")
                x, y = dx+float(label.get("x")), 32+float(label.get("y"))
                callout(root, title, x+18, y-10, 210, y+9, cursor="text")
            for i, line in enumerate(lines):
                text(root, 12, code_y+i*12, line, size=10, font_family="monospace",
                     **{"{http://www.w3.org/XML/1998/namespace}space": "preserve"})
            write_assets(root, out, name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path)
    parser.add_argument("--output-dir", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)
    build(args.bin_dir, args.output_dir)
