"""Check the alternate final step, optionally rebuilding its two Lean witnesses.

The first five comparisons are shared with generate.py. The last comparison
keeps the mask {3}, replacing 2 I by 2 (9999 I + Swap₀₂) / 10000.
Run with --write to regenerate the two Gram tables.
"""

import argparse
import json
from pathlib import Path
import sys

# Support the isolated interpreter used by the local audit.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from generate import FOOTER, HEADER, HERE, OUT, SCOPE, expand
from gram import certificate
from verify import WORDS, check_psd, combine, require


def main(write):
    data = json.loads((HERE / "chain.json").read_text())
    scale = data["scale"]
    require(scale == 100000 and data["masks"][-1] == [3], "unexpected final step")
    terms = expand(data["weights"][4], data["perms"])

    def entry(x, y):
        return sum(w for p, w in terms if x == tuple(y[j] for j in p))

    g5 = [[entry(x, y) for y in WORDS] for x in WORDS]
    swap = 2 * scale // 10000
    unit = 2 * scale - swap

    def endpoint_entry(x, y):
        a, b, c, d = y
        return unit * (x == y) + swap * (x == (c, b, a, d))

    endpoint = [[endpoint_entry(x, y) for y in WORDS] for x in WORDS]
    expr = (f"(fun x y => {unit} * iUnit x y + {swap} * "
            "iUnit x (y.2.2.1, y.2.1, y.1, y.2.2.2))")
    for sign, label, flag in [(-1, "Minus", "false"), (1, "Plus", "true")]:
        matrix = combine(endpoint, g5, sign, data["masks"][-1])
        # Fraction-free elimination mutates its matrix, preserving the Gram input here.
        rank = check_psd([row[:] for row in matrix])
        print(f"Swap{label} PSD, rank {rank}")
        if write:
            proof = certificate(matrix, f"swap{label}", f"iBoth s5 {expr} g5 {flag}")
            (OUT / f"Swap{label}.lean").write_text(
                HEADER.replace("generate.py", "swap.py")
                + "public import LeanPlayground.E17.Gram.Data\n"
                + SCOPE + proof + FOOTER
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the Lean witnesses")
    main(parser.parse_args().write)
