# Frege diagrams and the frame editor

*A short chapter on frege-diagrams. The tools are described in
[`docs/MANUAL.md`](../MANUAL.md), the figure language in
[`docs/LANGUAGE.md`](../LANGUAGE.md), and how to read the pictures in
[`docs/NOTATION.md`](../NOTATION.md). The Lean below is compiled, and its
outputs are pinned, in
[`FregeDiagrams/Explainer.lean`](../../FregeDiagrams/Explainer.lean); the two
pictures were drawn from that file.*

## What it is for

A frame condition, such as "every successor sees a dead end", is easier
to grasp from a picture than from its formula, but a picture drawn by hand
can drift from the formula, and nothing checks it. frege-diagrams draws both from one text. A figure is a formula, written
in a small language (FGD) with optional layout hints. From it the tool makes
two pictures, its LaTeX, and, through `fig_of%`, a Lean term that theorems
can talk about. A figure that is drawn is therefore also the figure that is
proved about.

## An example

The figure `t07_links`, from the tour of the features:

```
fig t07_links [dash u "-- "] =
  all t. if s <= t then ex u. (t R u° & not ex v. u R v)
```

It says that every ≤-successor `t` of `s` sees, by `R`, an infallible
state `u` (written `u°`) from which no `R`-arrow leads. The free name `s`
stands for an arbitrary infallible state. One command draws it:

```bash
lake exe framediag OUT --fig FregeDiagrams/Explainer.lean --def figs --links --no-pdf
```

| view A, the frame | view B, the formula tree, with binding links |
|---|---|
| ![view A of t07_links](img/t07_links.svg) | ![view B of t07_links](img/t07_links_B.svg) |

**View A** shows the frame the formula talks about. Each quantifier is a
notch on the arrow into the state it binds: ⊓ for `all t`, ∨ for `ex u`.
Red is what is claimed, black what is assumed. The crossed state means
"there is no such `v`".

**View B** is Frege's *Begriffsschrift* notation: the hypothesis `s ≤ t`
hangs below on its condition stroke, the conjunction is a fork, the negation
a tick under the stroke. Each binder is joined to its states by links in its
own colour, dashed in the Morse code of its name (the hint `dash u "-- "`
gives `u` another pattern).

The LaTeX, for the macro `\formula`:

    \forall t.\ s\le t\ \imp\ \exists u.\ t\mathrel{R^{\circ}} u \wedge \neg \exists v.\ u\mathrel{R} v

**In Lean.** The same text is kept in a Lean string, and `fig_of%` turns
one figure of it into a term, parsed when the file is elaborated:

```lean
def figs : String := r#"
fig t07_links [dash u "-- "] =
  all t. if s <= t then ex u. (t R u° & not ex v. u R v)
"#

def t07 : Fig := fig_of% figs "t07_links"
```

The library gives figures no meaning, since that depends on the logic; a
client gives one. Here `Form.denote` (about sixty lines) reads formulas in
frames with an order `le`, a relation `R` and fallible states `F`, and a
theorem says that the figure means exactly the condition it
illustrates:

```lean
def DeadEnds (M : Frame) : Prop :=
  ∀ s, ¬ M.F s → ∀ t, M.le s t → ∃ u, M.R t u ∧ ¬ M.F u ∧ ¬ ∃ v, M.R u v

@[figure_claim "t07_links"]
theorem t07_means (M : Frame) :
    (∀ s, ¬ M.F s → Form.denote M (fun _ => s) t07.body) ↔ DeadEnds M := by
  simp [t07, DeadEnds, Form.denote, …]
```

If the formula is edited so that it no longer means `DeadEnds`, the build
fails at `t07_means`. A figure with one judgement stroke is a claim, and
`#figure_claims figs` fails if a claim has no tagged theorem; here it lists
`t07_links: claim, FregeDiagrams.Explainer.t07_means`.

## How it works

**The language.** Formulas are built from chains of relations
(`s <=;R;<= y`, with `°` for infallible states), `all`, `ex`, `not`, `if …
then`, `&`, `|` and text leaves. Hints in brackets place states, bend arrows
and move notches. Hints never enter the meaning, so editing the layout
cannot break a theorem.

**The links.** Each binder's links form an exact minimum Steiner tree
(Dreyfus–Wagner) in a grid around view B, crossings costed first: optimal
for each binder given the others, not globally. `framediag --check` reports
routes that could be shorter and misplaced names.

**The editor.** `python3 tools/framedit/framedit.py FILE` opens the
figures of a `.fgd` file, or of a string in a Lean file, in a browser or in
VS Code. Lean draws everything shown, and every edit is an edit to the text:
a dragged state becomes a hint `t@(150,40)`, a dragged link a pin
`route u …`. Saving a changed formula lists where the figure is used
(`fig_of%` in Lean, `\formula` and `\diag` in TeX). A recording:
[`docs/tour/editor-demo.gif`](../tour/editor-demo.gif).

**What is checked.** Tested on the examples and on 2000 generated figures,
not proved: the round trip `parse (print d) = d`, the layout checks, and
that view A shows what the formula says and view B reads back to it
(`lake exe speccheck`).

## Where next

* [`docs/MANUAL.md`](../MANUAL.md): `framediag` and its options, the
  editor, LaTeX, and section 6 on giving figures a meaning.
* [`docs/LANGUAGE.md`](../LANGUAGE.md): the grammar, with syntax diagrams;
  [`docs/NOTATION.md`](../NOTATION.md): reading both views, and where they
  depart from Frege.
* The tour, one feature per figure:
  [`examples/tour.fgd`](../../examples/tour.fgd), to open in the editor, or
  as a page at
  [projects.fairflow.co.uk/frege-diagrams](https://projects.fairflow.co.uk/frege-diagrams/).
