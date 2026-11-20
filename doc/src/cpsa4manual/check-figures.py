"""Check figure packaging and regenerate assets without modifying the originals.

Repository-only maintainer tool; excluded from release source and installed data.

SVG and PNG comparisons are exact. PDF/EPS comparisons use rendered pixels,
so document creation dates do not cause false differences.
"""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def package_files():
    """Expand the two flat file inventories used by this package."""
    fields = {}
    current = None
    for line in (ROOT / "cpsa.cabal").read_text().splitlines():
        line = line.split("--", 1)[0].rstrip()
        if not line:
            continue
        if not line[0].isspace():
            key, sep, value = line.partition(":")
            current = key if sep and key in {
                "Data-Dir", "Data-Files", "Extra-Source-Files"} else None
            if current:
                fields[current] = value.split()
        elif current:
            fields[current].extend(line.split())
    result = set()
    for field, prefix in (("Data-Files", fields["Data-Dir"][0]),
                          ("Extra-Source-Files", ".")):
        for pattern in fields[field]:
            result.update(p.resolve() for p in (ROOT / prefix).glob(pattern)
                          if p.is_file())
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path)
    parser.add_argument("--make", default="make")
    args = parser.parse_args()
    env = dict(os.environ)
    # This subprocess owns its jobs; inherited make jobserver FDs are closed.
    env.pop("MAKEFLAGS", None)
    env.pop("MFLAGS", None)

    def make(*arguments, capture=False):
        return subprocess.run([args.make, "--no-print-directory", *arguments],
                              cwd=HERE, env=env, check=True, text=True,
                              stdout=subprocess.PIPE if capture else None)

    def inventory(kind):
        return make("-s", "print-figure-" + kind, capture=True).stdout.splitlines()

    files = inventory("files")
    required = [HERE / name for name in files]
    required += [HERE.parents[1] / "examples" / name
                 for name in inventory("inputs")]
    required += [HERE / name for name in
                 ("Makefile", "ltxmp.mk", "shape-figures.md")]
    packaged = package_files()
    errors = [f"Missing or unpackaged: {p.relative_to(ROOT)}"
              for p in required if not p.is_file() or p.resolve() not in packaged]
    # Keep maintenance code in Git, while shipping the assets it produces.
    for name in inventory("scripts"):
        script = HERE / name
        if not script.is_file():
            errors.append(f"Missing repository maintenance script: {name}")
        elif script.resolve() in packaged:
            errors.append(f"Maintenance script must not be packaged: {name}")
    if errors:
        raise SystemExit("\n".join(errors))
    with tempfile.TemporaryDirectory(prefix="cpsa-check-figures-") as work:
        work = Path(work)
        generated = work / "generated"
        generated.mkdir()
        arguments = ["figures", f"FIGURE_OUTPUT_DIR={generated}"]
        if args.bin_dir:
            arguments.append(f"CPSA_BIN_DIR={args.bin_dir.resolve()}")
        make(*arguments)
        for name in files:
            original, fresh = HERE / name, generated / name
            if original.suffix in {".pdf", ".eps"}:
                rendered = []
                for index, source in enumerate((original, fresh)):
                    target = work / f"render-{index}.ppm"
                    command = ["gs", "-q", "-dSAFER", "-dBATCH", "-dNOPAUSE",
                               "-sDEVICE=ppmraw", "-r96"]
                    if source.suffix == ".eps":
                        command.append("-dEPSCrop")
                    subprocess.run(command + [f"-sOutputFile={target}", str(source)],
                                   check=True, timeout=60)
                    rendered.append(target.read_bytes())
                equal = rendered[0] == rendered[1]
            else:
                equal = original.read_bytes() == fresh.read_bytes()
            if not equal:
                errors.append(f"Regeneration differs: {name}")
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"Verified packaging and regeneration of {len(files)} figure assets.")


if __name__ == "__main__":
    main()
