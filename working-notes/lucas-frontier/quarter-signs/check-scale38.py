"""Build the reduced-scale variant without modifying any original Lean sources."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def prepare(abc, price, out):
    root = out / "Cut38"
    root.mkdir()
    files = {}
    for line in (HERE / "scale38.sha256").read_text().splitlines():
        digest, filename = line.split()
        rel = Path(filename)
        module = ".".join(rel.with_suffix("").parts)
        base = {"OAI": abc, "LucasPrice": price}.get(rel.parts[0], HERE)
        dst = root / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(base / rel, dst)
        files[module] = dst, digest
    subprocess.run(["patch", "--fuzz=0", "--batch", "-p1", "-i",
                    str(HERE / "scale38.patch")], check=True, cwd=root)
    pattern = re.compile(r"^(.*?\bimport (?:all )?)([A-Za-z0-9_.]+)$", re.M)

    def redirect(match):
        mod = match[2]
        return match[1] + ("Cut38." if mod in files else "") + mod

    for dst, digest in files.values():
        dst.write_text(pattern.sub(redirect, dst.read_text()))
        if hashlib.sha256(dst.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Source mismatch after patching {dst}")
    for name in ("DoubleLog38", "Scale38"):
        shutil.copyfile(HERE / (name + ".lean"), out / (name + ".lean"))
    return ["Cut38." + mod for mod in files] + ["DoubleLog38", "Scale38"]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("abc", type=Path, help="pinned OpenAI lean/ directory")
    cli.add_argument("price", type=Path, help="parent of generated LucasPrice/")
    cli.add_argument("--prepare-only", action="store_true")
    args = cli.parse_args()
    out = Path(tempfile.mkdtemp(prefix="lucas-scale38-"))
    print(f"Output in {out}", flush=True)
    order = prepare(args.abc, args.price, out)
    print(f"Verified {len(order) - 2} generated Lean sources.", flush=True)
    if args.prepare_only:
        return
    os.environ["LEAN_PATH"] = str(out) + os.pathsep + os.environ["LEAN_PATH"]
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    version = subprocess.check_output(["lean", "--version"], text=True)
    if "version 4.34.1," not in version:
        raise RuntimeError(version)
    for mod in order:
        f = Path(*mod.split("."))
        print("Checking", mod, flush=True)
        run = subprocess.run(["lean", "-o", str(f.with_suffix(".olean")),
                              str(f.with_suffix(".lean"))], cwd=out, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(run.stdout, end="", flush=True)
        run.check_returncode()
        if re.search(r"sorryAx|declaration uses .sorry.|error:", run.stdout):
            raise RuntimeError(mod)
    subprocess.run(["leanchecker", "-v", "Cut38", "DoubleLog38", "Scale38"],
                   cwd=out, check=True, env={**os.environ, "LEAN_NUM_THREADS": "1"})
    print("Replay complete.")


if __name__ == "__main__":
    main()
