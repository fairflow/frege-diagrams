#!/usr/bin/env python3
"""Build the static tour page, docs/index.html, from examples/tour.fgd.

Run from the repository root, after `lake build framediag`:

    python3 docs/tour/make_page.py

It draws every figure of the tour twice with `lake exe framediag` (without
and with `--links`), keeps the SVGs in docs/tour/svg/, and writes
docs/index.html: each figure's comment and text beside its views. The page is
static: it is what the editor `tools/framedit/framedit.py` shows, without the
editing, which needs `framediag --serve` running on your machine.
docs/tour/editor-demo.gif is a recording of the editor, made by hand; this
script does not touch it.
"""
import html
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TOUR = ROOT / "examples" / "tour.fgd"
OUT = ROOT / "docs" / "tour" / "svg"
PAGE = ROOT / "docs" / "index.html"


def draw(outdir, links):
    cmd = ["lake", "exe", "framediag", str(outdir), "--fig", str(TOUR), "--no-pdf"]
    if links:
        cmd.append("--links")
    subprocess.run(cmd, cwd=ROOT, check=True)


def sections(text):
    """Split the tour into (comment lines, figure source lines) pieces.

    A piece is a run of comment lines followed by the statements up to the
    next blank line. The first piece (the file's header) has no figures.
    """
    out = []
    for block in re.split(r"\n\s*\n", text.strip()):
        lines = block.splitlines()
        comment = [l[2:].strip() for l in lines if l.startswith("--")]
        source = [l for l in lines if not l.startswith("--")]
        out.append((comment, source))
    return out


def figure_names(source):
    return re.findall(r"^fig\s+([A-Za-z0-9_]+)", "\n".join(source), re.M)


def views_of(name, plain, links):
    """The views the editor shows for one figure, as (caption, file) pairs."""
    a, b = plain / f"{name}.svg", plain / f"{name}_B.svg"
    if b.exists():  # both views: NAME.svg is view A
        return [("view A: the frame", f"{name}.svg", plain),
                ("view B: the formula tree", f"{name}_B.svg", plain),
                ("view B with binding links", f"{name}_B.svg", links)]
    # one view only ([views B]): NAME.svg is view B
    return [("view B: the formula tree", f"{name}.svg", plain),
            ("view B with binding links", f"{name}.svg", links)]


def main():
    with tempfile.TemporaryDirectory() as tmp:
        plain, links = Path(tmp) / "plain", Path(tmp) / "links"
        plain.mkdir()
        links.mkdir()
        draw(plain, False)
        draw(links, True)
        version = subprocess.run(["lake", "exe", "framediag", "--version"], cwd=ROOT,
                                 capture_output=True, text=True).stdout.strip()
        if OUT.exists():
            shutil.rmtree(OUT)
        OUT.mkdir(parents=True)
        shutil.copy(plain / "legend.svg", OUT / "legend.svg")

        parts = []
        header, *rest = sections(TOUR.read_text())
        defaults = []
        for comment, source in rest:
            names = figure_names(source)
            para = re.sub(r"`([^`]+)`", r"<code>\1</code>", html.escape(" ".join(comment)))
            src = html.escape("\n".join(source))
            if not names:  # the file-wide defaults
                defaults.append(f'<section><p>{para}</p><pre>{src}</pre></section>')
                continue
            figs = []
            for name in names:
                cells = []
                for caption, fname, srcdir in views_of(name, plain, links):
                    kind = "links" if srcdir == links else "plain"
                    target = f"{kind}-{fname}"
                    shutil.copy(srcdir / fname, OUT / target)
                    cells.append(f'<figure><img src="tour/svg/{target}" alt="{name}, {caption}" '
                                 f'loading="lazy"><figcaption>{caption}</figcaption></figure>')
                figs.append(f'<div class="views"><h3><code>{name}</code></h3>{"".join(cells)}</div>')
            parts.append(f'<section><p>{para}</p><pre>{src}</pre>{"".join(figs)}</section>')

    PAGE.write_text(TEMPLATE.format(version=html.escape(version),
                                    defaults="\n".join(defaults),
                                    body="\n".join(parts)))
    print(f"wrote {PAGE.relative_to(ROOT)} and {len(list(OUT.iterdir()))} SVGs in "
          f"{OUT.relative_to(ROOT)}", file=sys.stderr)


TEMPLATE = """<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>frege-diagrams: a tour of the figure language</title>
<meta name="description" content="Frege-style formula trees and Kripke frame pictures drawn by Lean from one text: the tour of the figure language FGD, figure by figure.">
<style>
:root {{ color-scheme: light; }}
body {{ font-family: system-ui, sans-serif; line-height: 1.55; max-width: 64rem; margin: 2.5rem auto; padding: 0 1rem; color: #1d1d1f; background: #fff; }}
h1 {{ font-size: 1.6rem; margin-bottom: .25rem; }}
h2 {{ font-size: 1.2rem; margin-top: 2.4rem; }}
h3 {{ font-size: .95rem; margin: 1rem 0 .4rem; }}
p.lead {{ margin-top: 0; opacity: .8; }}
section {{ border-top: 1px solid #ddd; padding-top: 1rem; margin-top: 1.6rem; }}
pre {{ overflow-x: auto; padding: .7rem .9rem; border-radius: 6px; background: #f3f3f5; font-size: .85rem; }}
.views {{ display: flex; flex-wrap: wrap; gap: .8rem 1.2rem; align-items: flex-end; }}
.views h3 {{ flex-basis: 100%; }}
figure {{ margin: 0; max-width: 100%; }}
figure img {{ display: block; max-width: 100%; height: auto; border: 1px solid #eee; border-radius: 4px; background: #fff; }}
figcaption {{ font-size: .8rem; opacity: .75; margin-top: .2rem; }}
.box {{ border: 1px solid #ccd; border-radius: 6px; padding: .2rem 1rem .8rem; background: #fafafc; }}
footer {{ margin-top: 3rem; font-size: .85rem; opacity: .7; }}
</style>
</head>
<body>
<h1>frege-diagrams: a tour</h1>
<p class="lead">Kripke frame pictures and Frege-style formula trees, drawn by Lean from one text.</p>

<p>One short text in the figure language FGD describes a formula of modal or
first-order logic, with hints for its layout. From it the tool draws
<em>view A</em>, the Kripke frame the formula talks about, and <em>view B</em>,
the formula as a tree in the notation of Frege's <em>Begriffsschrift</em>,
optionally with the binding links from each quantifier to the states it
binds. This page shows the tour that comes with the editor,
<code>examples/tour.fgd</code>, figure by figure: each figure's text, with
its comment, beside the pictures drawn from it.</p>

<p>The pictures here are fixed. In the editor every change to a picture (a
dragged state, a moved notch, a pinned link) is a change to the text, and
every change to the text redraws the pictures. The editor runs on your own
machine, because each redraw is done by the compiled Lean program:</p>

<div class="box">
<h2 style="margin-top:.8rem">Run the editor yourself</h2>
<p>You need git, <a href="https://lean-lang.org/install/">elan</a> (Lean's
version manager, which fetches the right Lean by itself) and Python 3.</p>
<pre>git clone https://github.com/fairflow/frege-diagrams
cd frege-diagrams && lake build framediag
python3 tools/framedit/framedit.py examples/tour.fgd</pre>
<p>The last command opens the editor in your browser, on a local address.
Each comment below says what to try there.</p>
</div>

<figure style="margin-top:1.2rem">
<img src="tour/editor-demo.gif" width="1000" height="276" alt="The editor on figure 10: the name of u is moved in view A, and each move shows the line of text it rewrites, the old line struck through and the new one below">
<figcaption>The editor on figure 10 (a recording): each move of the name
of <em>u</em> in view A rewrites its position hint, and the banner shows the
old line of text struck through and the new one below. The formula, and so
view B, is unchanged.</figcaption>
</figure>

<p>More: <a href="https://github.com/fairflow/frege-diagrams">the repository</a>
(README and quick start), <a href="https://github.com/fairflow/frege-diagrams/blob/main/docs/NOTATION.md">reading
the pictures</a>, <a href="https://github.com/fairflow/frege-diagrams/blob/main/docs/LANGUAGE.md">the
figure language</a>, <a href="https://github.com/fairflow/frege-diagrams/blob/main/docs/MANUAL.md">the
manual</a>.</p>

<h2>The figures</h2>
<p>The file begins with defaults that hold for every figure below it:</p>
{defaults}
{body}

<section>
<h3>Legend</h3>
<figure><img src="tour/svg/legend.svg" alt="legend of the line styles" loading="lazy"></figure>
</section>

<footer>
Drawn by <code>{version}</code> with <code>docs/tour/make_page.py</code>.
frege-diagrams is open source under the Apache License 2.0.
· <a href="https://projects.fairflow.co.uk/visual-aids/">Five visual aids</a>
</footer>
</body>
</html>
"""

if __name__ == "__main__":
    main()
