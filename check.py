"""Run from any directory. Use --full for the longer certificates."""
import argparse
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def run(folder, *cmd):
    print(f"[{folder}] {' '.join(cmd)}", flush=True)
    subprocess.run(cmd, cwd=ROOT / folder, check=True)


def python(folder, *args):
    run(folder, sys.executable, "-B", *args)


def main():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true",
                        help="also replay the C++ proofs and run the recurrence bounds")
    full = parser.parse_args().full
    for name in ("ribbons", "darts", "dominoes", "mondrian"):
        python(name, "check.py")
    python("ribbons", "quadrant.py")
    python("darts", "growth.py")
    python("flips", "layers.py")
    python("scalene", "candidates.py")
    python("scalene", "threshold.py")
    python("forty", "verify40.py")
    python("hexagons", "nine.py")
    python("hexagons", "check_hexagons.py", "10")
    python("flips", "verify.py")
    python("flips", "detour.py")
    python("dominoes", "seventh.py")
    python("pillows", "check.py")
    python("pillows", "factors.py")
    python("pillows", "spectrum.py")
    python("pillows", "gcd_check.py", "36" if full else "24")
    python("flips", "frozen.py")
    examples = sorted((ROOT/"triangles"/"examples").glob("*.json"))
    assert len(examples) == 4
    python("triangles", "verify.py", *("examples/" + f.name for f in examples))
    python("triangles", "endpoints.py")
    python("triangles", "small.py")
    for study in ("stars60", "heptagon", "stone_tree", "strip", "contacts"):
        python("explorations", study + ".py")
    python("explorations", "heptagon.py", "--four")
    python("explorations", "second.py", "--four")
    python("explorations", "dimensions.py")
    python("explorations/six-squares", "survey.py")
    python("explorations/six-squares", "nine.py")
    python("explorations/six-squares", "levels.py")
    python("explorations/six-squares", "verify.py", *(["--search"] if full else []))
    if not full:
        python("explorations/six-squares", "verify.py", "--seven")
    if full:
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            exe = str(Path(tmp) / "support")
            run("dominoes", "g++", "-O3", "-std=c++17", "support.cpp", "-o", exe)
            run("dominoes", exe)
        python("explorations", "strip.py", "--seven")
        python("explorations/six-squares", "verify.py", "--seven", "--search")
        run("scalene", "bash", "run.sh", "check")
        python("triangles", "effective.py")
        python("triangles/cubic", "reduce.py")
        python("triangles/cubic", "test.py")
    print("Full checks passed" if full else "Quick checks passed")


if __name__ == "__main__":
    main()
