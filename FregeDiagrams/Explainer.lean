/-
The examples of the explainer `docs/explainer/frege-diagrams.md`, compiled.

Every Lean snippet the explainer shows is here, and every output it quotes
is pinned by `#guard_msgs`.  The meaning given to figures below (`Frame`,
`Form.denote`) is a small client's, written for the example: the library
itself gives figures no meaning (MANUAL.md, section 6).
-/
import FregeDiagrams.Claims
import FregeDiagrams.Latex

namespace FregeDiagrams.Explainer

open FregeDiagrams

/-! ## 1. One text -/

/-- The figure `t07_links` of the tour (`examples/tour.fgd`). -/
def figs : String := r#"
fig t07_links [dash u "-- "] =
  all t. if s <= t then ex u. (t R u° & not ex v. u R v)
"#

def t07 : Fig := fig_of% figs "t07_links"

/-! ## 2. The formula in LaTeX -/

/-- info: "\\forall t.\\ s\\le t\\ \\imp\\ \\exists u.\\ t\\mathrel{R^{\\circ}} u \\wedge \\neg \\exists v.\\ u\\mathrel{R} v" -/
#guard_msgs in
#eval t07.toLatex

/-! ## 3. A meaning, given by a client -/

/-- A frame with an order, an accessibility relation and fallible states. -/
structure Frame where
  W : Type
  le : W → W → Prop
  R : W → W → Prop
  F : W → Prop

/-- Reflexive-transitive closure, for `⇝`. -/
inductive Star {W : Type} (r : W → W → Prop) : W → W → Prop
  | refl (a : W) : Star r a a
  | step {a b c : W} : r a b → Star r b c → Star r a c

def Rel.denote (M : Frame) : Rel → M.W → M.W → Prop
  | .le => M.le
  | .sqle => fun a b => M.le a b ∧ ¬ M.F b
  | .R => M.R
  | .Rinf => fun a b => M.R a b ∧ ¬ M.F b
  | .reach => Star (fun a b => M.le a b ∨ M.R a b)
  | .eq => Eq
  | .ne => fun a b => a ≠ b
  | .named _ _ => fun _ _ => False   -- a labelled relation: none in this frame

/-- `r₁;r₂;…` is relational composition. -/
def Composite.denote (M : Frame) : Composite → M.W → M.W → Prop
  | [] => Eq
  | r :: rs => fun a b => ∃ m, Rel.denote M r a m ∧ Composite.denote M rs m b

/-- `x°`: the state is infallible. -/
def St.denote (M : Frame) (ρ : String → M.W) (x : St) : Prop :=
  if x.inf then ¬ M.F (ρ x.name) else True

def Steps.denote (M : Frame) (ρ : String → M.W) : M.W → List (Composite × St) → Prop
  | _, [] => True
  | a, (c, x) :: rest =>
      Composite.denote M c a (ρ x.name) ∧ St.denote M ρ x ∧ Steps.denote M ρ (ρ x.name) rest

def update (M : Frame) (ρ : String → M.W) (x : String) (w : M.W) : String → M.W :=
  fun y => if y = x then w else ρ y

mutual
def Form.denote (M : Frame) (ρ : String → M.W) : Form → Prop
  | .chain x steps => St.denote M ρ x ∧ Steps.denote M ρ (ρ x.name) steps
  | .text _ m => Form.denoteOpt M ρ m
  | .all x b => ∀ w, Form.denote M (update M ρ x w) b
  | .ex x b => ∃ w, Form.denote M (update M ρ x w) b
  | .not b => ¬ Form.denote M ρ b
  | .imp hs c => Form.denoteAll M ρ hs → Form.denote M ρ c
  | .and ps => Form.denoteAll M ρ ps
  | .or ps => Form.denoteAny M ρ ps
def Form.denoteAll (M : Frame) (ρ : String → M.W) : List Form → Prop
  | [] => True
  | f :: fs => Form.denote M ρ f ∧ Form.denoteAll M ρ fs
def Form.denoteAny (M : Frame) (ρ : String → M.W) : List Form → Prop
  | [] => False
  | f :: fs => Form.denote M ρ f ∨ Form.denoteAny M ρ fs
/-- A text leaf means its meaning; one without a meaning is schematic and
means nothing here. -/
def Form.denoteOpt (M : Frame) (ρ : String → M.W) : Option Form → Prop
  | none => False
  | some f => Form.denote M ρ f
end

/-- The condition the figure illustrates: every ≤-successor of an
infallible state sees an infallible dead end. -/
def DeadEnds (M : Frame) : Prop :=
  ∀ s, ¬ M.F s → ∀ t, M.le s t → ∃ u, M.R t u ∧ ¬ M.F u ∧ ¬ ∃ v, M.R u v

/-! ## 4. The figure means exactly that -/

@[figure_claim "t07_links"]
theorem t07_means (M : Frame) :
    (∀ s, ¬ M.F s → Form.denote M (fun _ => s) t07.body) ↔ DeadEnds M := by
  simp [t07, DeadEnds, Form.denote, Form.denoteAll, St.denote, Steps.denote,
    Composite.denote, Rel.denote, update, and_assoc]

/--
info: #figure_claims figs: 1 figures
t07_links: claim, FregeDiagrams.Explainer.t07_means
-/
#guard_msgs in
#figure_claims figs

end FregeDiagrams.Explainer
