"""Run the database mapping regression with a built cpsa4db executable."""

import argparse
from pathlib import Path
import subprocess


FIXTURE = """
(defprotocol db-cover basic
  (defrole sender (vars (x text)) (trace (send x) (send x))))

(defskeleton db-cover
  (vars (r text))
  (defstrand sender 1 (x r))
  (label 0)
  (seen-ops (2 (operation legacy) (strand-map 0))
            (3 (operation no-map))
            (4)))

(defskeleton db-cover
  (vars (a text))
  (defstrand sender 1 (x a))
  (label 2) (parent 0) (shape))

(defskeleton db-cover
  (vars (b c text))
  (defstrand sender 1 (x c))
  (defstrand sender 2 (x b))
  (label 3) (parent 0)
  (operation extension) (strand-map 1)
  (seen 2)
  (seen-ops (2 (operation generalization) (strand-map 0)))
  (seen-ops (COVERING (homomorphism-check MAPPING))))

(defskeleton db-cover
  (vars (d text))
  (defstrand sender 1 (x d))
  (label 4) (parent 0))
"""


def convert(binary, mapping, covering="2", fixture=FIXTURE):
    return subprocess.run(
        [binary],
        input=fixture.replace("COVERING", covering).replace("MAPPING", mapping),
        text=True, capture_output=True, timeout=30,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cpsa4db", type=Path)
    binary = parser.parse_args().cpsa4db.resolve()

    result = convert(binary, "1")
    assert result.returncode == 0, result.stderr
    lines = result.stdout.splitlines()
    coverage = sorted(line for line in lines if "(homomorphism-check)" in line)
    assert coverage == sorted([
        "(step 3 (homomorphism-check) 2)",
        "(stwa 3 1 (homomorphism-check) 2 0)",
        "(mtwa 3 b (homomorphism-check) 2 a)",
    ]), coverage
    legacy = {
        "(step 0 (legacy) 2)",
        "(stwa 0 0 (legacy) 2 0)",
        "(mtwa 0 r (legacy) 2 a)",
        "(step 0 (no-map) 3)",
        "(step 0 (new) 4)",
        "(step 3 (generalization) 2)",
        "(stwa 3 0 (generalization) 2 0)",
        "(mtwa 3 c (generalization) 2 a)",
    }
    assert legacy.issubset(lines), legacy.difference(lines)
    extension = {
        "(step 0 (extension) 3)",
        "(stwa 0 0 (extension) 3 1)",
        "(mtwa 0 r (extension) 3 b)",
    }
    assert extension.issubset(lines), extension.difference(lines)

    for mapping, covering, diagnostic in [
        ("bad", "2", "Malformed strand map"),
        ("", "2", "Invalid homomorphism-check strand map"),
        ("-1", "2", "Invalid homomorphism-check strand map"),
        ("2", "2", "Invalid homomorphism-check strand map"),
        ("1", "99", "Cannot find homomorphism-check skeleton 99"),
        ("1", "3", "Self reference in homomorphism-check"),
    ]:
        result = convert(binary, mapping, covering)
        assert result.returncode != 0 and diagnostic in result.stderr, result

    longer_source = FIXTURE.replace("(defstrand sender 1 (x a))",
                                    "(defstrand sender 2 (x a))")
    result = convert(binary, "0", fixture=longer_source)
    assert result.returncode != 0, result
    assert "Invalid homomorphism-check strand map" in result.stderr, result.stderr
    print("Database mapping regressions passed.")


if __name__ == "__main__":
    main()
