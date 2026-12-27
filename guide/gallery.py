"""Rebuild the self-contained gallery and its smaller download from the repo root."""
import base64
import html
from pathlib import Path
import re
import subprocess
from xml.etree import ElementTree
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "guide" / "polygon-tilings-gallery.html"
TITLES = {
    "flips/five.svg": "Five triangles before and after the moves",
    "flips/rooms.svg": "Three joined copies and their straightened version",
    "forty/forty-A.svg": "A blocked seam of length seven",
}
CSS = """body{background:#eff4f7;margin:0;color:#193752;font:17px/1.5 system-ui,sans-serif}
main{max-width:900px;margin:0 auto;padding:12px}
h1{font: bold 36px Georgia,serif;letter-spacing:-1px;margin-bottom:8px}
h2{font-size:21px}
section{background:white;border-radius:14px;margin:20px 0;padding:12px 18px 20px}
img{display:block;width:100%;max-height:600px;object-fit:contain}
a{color:#08675d}
small{display:block;font-size:13px;margin-top:13px;color:#3f6173}
@media(max-width:580px){section{padding:4px 10px 14px}
h2{font-size:17px}
main{padding:8px}
}
@media print{section{break-inside:avoid}
}
"""


def entries():
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    rows = re.findall(r'^### (\d+\. .+?)\n\n<a href="([^"]+\.svg)"', readme, re.M)
    paths = {path for _, path in rows}
    tracked = set(subprocess.check_output(
        ["git", "ls-files", "*.svg"], cwd=ROOT, text=True
    ).splitlines())
    if len(rows) != 18 or len(paths) != len(rows) or not paths <= tracked:
        raise ValueError("Check the README gallery headings and SVG paths")
    for path in sorted(tracked - paths):
        title = ElementTree.parse(ROOT / path).getroot().findtext("{http://www.w3.org/2000/svg}title")
        rows.append((f"{len(rows)+1}. {title or TITLES[path]}", path))
    return rows


def build():
    rows = entries()
    parts = [f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Polygon tilings · All {len(rows)} illustrations</title>
<style>{CSS}</style></head><body>
<main id="top"><h1>Polygon tilings</h1>
All {len(rows)} illustrations are embedded in this file. Zoom in for details.
<p><a href="#p1">Main results</a> · <a href="#p13">Explorations</a> · <a href="#p19">Additional diagrams</a></p>
Ian Doxsee · Developed with extensive use of Astra."""]
    for i, (title, path) in enumerate(rows, 1):
        if i == 13:
            parts.append("<h2>Six explorations</h2>")
        if i == 19:
            parts.append("<h2>Additional diagrams</h2>")
        data = base64.b64encode((ROOT / path).read_bytes()).decode("ascii")
        cap = html.escape(title)
        parts.append(f'<section id="p{i}"><h2>{cap}</h2>'
                     f'<img alt="{cap}" src="data:image/svg+xml;base64,{data}">'
                     f'<small>{html.escape(path)} · <a href="#top">Back to top</a></small></section>')
    parts.append("</main></body></html>\n")
    page = "\n".join(parts).encode("utf-8")
    OUTPUT.write_bytes(page)
    with ZipFile(OUTPUT.with_suffix(".zip"), "w") as archive:
        archive.writestr(ZipInfo(OUTPUT.name), page, compress_type=ZIP_DEFLATED, compresslevel=9)
    print(f"Embedded {len(rows)} illustrations in {OUTPUT.name}")


if __name__ == "__main__":
    build()
