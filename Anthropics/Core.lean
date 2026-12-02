import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic

open Classical
open BigOperators

namespace Anthropics
noncomputable section

/-!
# Core Anthropic Framework

This module is intentionally domain-neutral. It defines the reusable mathematical
language used by concrete case studies (such as Sleeping Beauty), without encoding
any one puzzle directly.
-/

/-
  Core idea:
  - W : worlds
  - P : perspectives / centered states
  - each perspective belongs to exactly one world
  - obs : what the agent experiences from a perspective
  - a theory supplies a weight on perspectives
  - posterior = normalized weight restricted to matching observations
-/

section Core

variable {W P O : Type}

/-- A perspective is centered in exactly one world. -/
class Centered (W P : Type) where
  worldOf : P → W

/-- Finite-support assumptions to keep the first model simple. -/
class FiniteWorlds (W : Type) where
  fintype : Fintype W
attribute [instance, implicit_reducible] FiniteWorlds.fintype

class FinitePerspectives (P : Type) where
  fintype : Fintype P
attribute [instance, implicit_reducible] FinitePerspectives.fintype

/-- Observation map: what a perspective looks like from the inside. -/
structure Model (W P O : Type) [Centered W P] where
  obs : P → O

/-- A prior over worlds, not yet over perspectives. -/
structure WorldPrior (W : Type) [Fintype W] where
  weight : W → ℝ
  nonneg : ∀ w, 0 ≤ weight w
  nonzero_total : 0 < ∑ w, weight w

/--
A selector is the extra anthropic ingredient.
Given a world and a perspective, it says how that perspective is weighted.
This is where halfer/thirder/SSA/SIA-like differences live.

Interpretation note:
the selector is usually not fixed by empirical setup alone. It is a modeling
choice introduced to close an underdetermined centered-conditioning problem.
In that sense, it is an explicit theoretical artifact.
-/
structure Selector (W P : Type) [Centered W P] where
  locWeight : W → P → ℝ
  nonneg : ∀ w p, 0 ≤ locWeight w p
  supports_center :
    ∀ w p, Centered.worldOf p ≠ w → locWeight w p = 0

/-- Joint unnormalized weight on a centered state. -/
def jointWeight
    [Fintype W] [Centered W P]
    (π : WorldPrior W) (σ : Selector W P) (p : P) : ℝ :=
  π.weight (Centered.worldOf p) * σ.locWeight (Centered.worldOf p) p

/-- Evidence/observation predicate on centered states. -/
abbrev Evidence (P : Type) := P → Prop

/-- Unnormalized posterior weight after conditioning on centered evidence. -/
def postWeight
    [Fintype W] [Centered W P]
    (π : WorldPrior W) (σ : Selector W P) (E : Evidence P) (p : P) : ℝ :=
  if E p then jointWeight π σ p else 0

/-- Total mass of centered evidence. -/
def evidenceMass
    [Fintype P] [Fintype W] [Centered W P]
    (π : WorldPrior W) (σ : Selector W P) (E : Evidence P) : ℝ :=
  ∑ p, postWeight π σ E p

/-- Posterior credence of a world after centered conditioning. -/
def worldMassNumerator
    [Fintype P] [Fintype W] [Centered W P]
    (π : WorldPrior W) (σ : Selector W P) (E : Evidence P) (w : W) : ℝ :=
  ((Finset.univ.filter (fun p => Centered.worldOf p = w)).sum
    (fun p => postWeight π σ E p))

/-- Posterior credence when evidence mass is known nonzero. -/
def worldPosteriorNZ
    [Fintype P] [Fintype W] [Centered W P]
    (π : WorldPrior W) (σ : Selector W P) (E : Evidence P)
    (_hZ : evidenceMass π σ E ≠ 0) (w : W) : ℝ :=
  worldMassNumerator π σ E w / evidenceMass π σ E

/-- Totalized posterior: returns `0` in the degenerate zero-mass case. -/
def worldPosterior
    [Fintype P] [Fintype W] [Centered W P]
    (π : WorldPrior W) (σ : Selector W P) (E : Evidence P) (w : W) : ℝ :=
  let Z := evidenceMass π σ E
  if h : Z = 0 then 0
  else worldPosteriorNZ π σ E h w

lemma worldPosterior_eq_worldPosteriorNZ
    [Fintype P] [Fintype W] [Centered W P]
    (π : WorldPrior W) (σ : Selector W P) (E : Evidence P)
    (hZ : evidenceMass π σ E ≠ 0) (w : W) :
    worldPosterior π σ E w = worldPosteriorNZ π σ E hZ w := by
  simp [worldPosterior, hZ]

/--
Posterior credence in a centered proposition `A` (e.g. "today is Tuesday",
"my species is long-lived") after conditioning on centered evidence `E`.
Returns `0` in the degenerate zero-mass case.
-/
def centeredPosterior
    [Fintype P] [Fintype W] [Centered W P]
    (π : WorldPrior W) (σ : Selector W P) (E A : Evidence P) : ℝ :=
  let Z := evidenceMass π σ E
  if _h : Z = 0 then 0
  else (∑ p, if A p then postWeight π σ E p else 0) / Z

end Core

/-
  A notion of "well-posed anthropic problem":
  worlds + centered states + observation map + selector.
  Without a selector, world priors alone do not determine self-locating posteriors.
-/
section WellPosedness

variable {W P O : Type} [Centered W P] [Fintype W] [Fintype P]

structure AnthropicProblem where
  model : Model W P O
  prior : WorldPrior W
  selector : Selector W P

/-- Observation-generated evidence. -/
def sees (M : Model W P O) (o : O) : Evidence P := fun p => M.obs p = o

end WellPosedness

/-
  Explicitly representing Dadadarren-style "perspective" as primitive.
  (The full PBR formalization, with no selector and no self-locating credences,
  is in `Anthropics/PBR.lean`.)
  A perspective need not be reducible to just (world × observer × time) in the theory.
  But we can still allow such a reduction when desired.
-/
section PerspectiveLayer

/--
Primitive-centered ontology.
This does not force a perspective to be merely a tuple of physical coordinates.
-/
structure PerspectiveModel (W P O : Type) [Centered W P] where
  obs : P → O
  indist : P → P → Prop
  indist_refl : ∀ p, indist p p
  indist_symm : ∀ p q, indist p q → indist q p
  indist_trans : ∀ p q r, indist p q → indist q r → indist p r

/--
Indistinguishability classes make explicit what the agent cannot tell apart.
Anthropic disagreement often appears when theories treat these classes either
as the objects of uncertainty, or as insufficient to define a probability measure.
-/
def observationallyEquivalent
    {W P O : Type} [Centered W P]
    (M : PerspectiveModel W P O) : P → P → Prop :=
  M.indist

end PerspectiveLayer

/-
  This encodes the meta-point:
  anthropic puzzles are underdetermined until a selector is chosen.
-/
section Misspecification

variable {W P O : Type} [Centered W P] [Fintype W] [Fintype P]

/--
A problem statement without a selector is not yet enough to determine
centered posteriors. This is the formal place where "misspecification"
can live.

Philosophically: selector-free data often leaves multiple centered updates
compatible with the same setup. Adding a selector is a completion step, not a
measurement result.
-/
structure UnderspecifiedProblem where
  model : Model W P O
  prior : WorldPrior W

/--
A completion of the problem by supplying a selector.
-/
structure Completion (U : UnderspecifiedProblem (W := W) (P := P) (O := O)) where
  selector : Selector W P

end Misspecification

end
end Anthropics

