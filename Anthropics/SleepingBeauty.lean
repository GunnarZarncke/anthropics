import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

import Anthropics.SleepingBeautyModel

open Classical
open BigOperators

namespace Anthropics

/-!
This file extends the earlier core.

It adds:
- selector-free world-only conditioning
- selector-free global and repeated-local betting semantics
- selector-dependent centered evaluation
- Sleeping Beauty instances showing the fault lines

The moral:
many "anthropic" disagreements are really disagreements about
which evaluation map is intended.

This module deliberately separates:
- world-only updating (`worldPosteriorOnly`);
- centered updating (`worldPosterior` with a selector);
- decision criteria (`expectedGlobal`, `expectedLocalRepeated`, `expectedCentered`).
-/
noncomputable section

section CoreExtensions

variable {W P : Type} [Centered W P] [Fintype W] [Fintype P]

/-- Perspectives belonging to a world. -/
def perspectivesInWorld (w : W) : Finset P :=
  Finset.univ.filter (fun p => Centered.worldOf p = w)

omit [Fintype W] in
lemma mem_perspectivesInWorld_iff (w : W) (p : P) :
    p ∈ perspectivesInWorld w ↔ Centered.worldOf p = w := by
  simp [perspectivesInWorld]

/-- World-level evidence, as opposed to centered evidence. -/
abbrev WorldEvidence (W : Type) := W → Prop

def worldPostWeight (π : WorldPrior W) (Ew : WorldEvidence W) (w : W) : ℝ :=
  if Ew w then π.weight w else 0

def worldEvidenceMass (π : WorldPrior W) (Ew : WorldEvidence W) : ℝ :=
  ∑ w, worldPostWeight π Ew w

/-- Posterior from world-only evidence. No selector involved. -/
def worldPosteriorOnly (π : WorldPrior W) (Ew : WorldEvidence W) (w : W) : ℝ :=
  let Z := worldEvidenceMass π Ew
  if _h : Z = 0 then 0 else worldPostWeight π Ew w / Z

/-- A one-shot ex ante contract. -/
abbrev GlobalBet (W : Type) := W → ℝ

/-- A payoff specified at each perspective. -/
abbrev LocalBet (P : Type) := P → ℝ

/-- Expected value of a one-shot global contract. -/
def expectedGlobal (π : WorldPrior W) (g : GlobalBet W) : ℝ :=
  ∑ w, π.weight w * g w

/--
Expected total payoff of a repeated local bet:
in each world, sum all actual local payoffs in that world,
then average over the world prior.
This is selector-free.
-/
def expectedLocalRepeated (π : WorldPrior W) (b : LocalBet P) : ℝ :=
  ∑ w, π.weight w * ((perspectivesInWorld w).sum (fun p => b p))

/--
Centered expected value under a selector and centered evidence:
this is the explicitly anthropic / perspective-weighted semantics.
-/
def expectedCentered (π : WorldPrior W) (σ : Selector W P) (E : Evidence P) (b : LocalBet P) : ℝ :=
  let Z := evidenceMass π σ E
  if _h : Z = 0 then 0
  else (∑ p, postWeight π σ E p * b p) / Z

end CoreExtensions

/-! ## Sleeping Beauty instance reusing the earlier core -/
namespace SleepingBeauty

/-!
### Position Mapping (Explicit)

This extension separates commonly conflated positions:

- `worldPosteriorOnly` + `awakeWorldEvidence`:
  world-level (selector-free) updating.
  This corresponds to "keep world odds at prior" style claims.
  In this model, the same world-level update gives
  `world_only_monday_heads = 1/2`.

- `awakeningCountSelector` (`thirderSelector` alias):
  centered counting semantics (equal mass per awakening).

- `splitWorldMassSelector` (`halferSelector` alias):
  centered split-world-mass semantics (world mass spread over centered states).

`expectedGlobal`, `expectedLocalRepeated`, and `expectedCentered` are kept separate
so credence claims and decision-fairness claims are not accidentally identified.
-/

abbrev awakeWorldEvidence : WorldEvidence World := fun _ => True
abbrev mondayWorldEvidence : WorldEvidence World := fun _ => True
abbrev awakeningCountSelector : Selector World Perspective := thirderSelector
abbrev splitWorldMassSelector : Selector World Perspective := halferSelector

private lemma univ_world :
    (Finset.univ : Finset World) = {World.heads, World.tails} := by
  ext w
  cases w <;> simp

private lemma univ_perspective :
    (Finset.univ : Finset Perspective) = {Perspective.HM, Perspective.TM, Perspective.TT} := by
  ext p
  cases p <;> simp

private lemma perspectivesInWorld_heads :
    perspectivesInWorld (W := World) (P := Perspective) World.heads = {Perspective.HM} := by
  ext p
  cases p <;> simp [perspectivesInWorld, Centered.worldOf]

private lemma perspectivesInWorld_tails :
    perspectivesInWorld (W := World) (P := Perspective) World.tails = {Perspective.TM, Perspective.TT} := by
  ext p
  cases p <;> simp [perspectivesInWorld, Centered.worldOf]

private lemma evidenceMass_thirder_awake :
    evidenceMass fairPrior awakeningCountSelector awakeEvidence = (3 : ℝ) / 2 := by
  simp [evidenceMass, postWeight, jointWeight, awakeningCountSelector, awakeEvidence, sees,
    coarseModel, fairPrior, thirderSelector, thirderLocWeight, univ_perspective, Centered.worldOf]
  ring_nf

private lemma evidenceMass_halfer_awake :
    evidenceMass fairPrior splitWorldMassSelector awakeEvidence = (1 : ℝ) := by
  simp [evidenceMass, postWeight, jointWeight, splitWorldMassSelector, awakeEvidence, sees,
    coarseModel, fairPrior, halferSelector, halferLocWeight, univ_perspective, Centered.worldOf]
  ring_nf

/-- One-shot global bet on Heads. -/
def globalHeadsBet (price reward : ℝ) : GlobalBet World
  | World.heads => reward - price
  | World.tails => -price

/--
Repeated local bet on Heads:
the bet is offered at every awakening.
-/
def localHeadsBet (price reward : ℝ) : LocalBet Perspective
  | Perspective.HM => reward - price
  | Perspective.TM => -price
  | Perspective.TT => -price

/--
Local Heads bet offered only on Monday.
This removes the repeated-offer asymmetry.
-/
def mondayOnlyHeadsBet (price reward : ℝ) : LocalBet Perspective
  | Perspective.HM => reward - price
  | Perspective.TM => -price
  | Perspective.TT => 0

/-! ### Key disambiguations -/

/--
World-only posterior after coarse awakening remains 1/2.
No selector appears anywhere.
-/
theorem world_only_awake_heads :
    worldPosteriorOnly fairPrior awakeWorldEvidence World.heads = (1 : ℝ) / 2 := by
  have hZ : ((2 : ℝ)⁻¹ + (2 : ℝ)⁻¹) ≠ 0 := by norm_num
  rw [worldPosteriorOnly]
  simp [worldEvidenceMass, worldPostWeight, fairPrior, awakeWorldEvidence, univ_world, hZ]
  ring_nf

theorem world_only_monday_heads :
    worldPosteriorOnly fairPrior mondayWorldEvidence World.heads = (1 : ℝ) / 2 := by
  have hZ : ((2 : ℝ)⁻¹ + (2 : ℝ)⁻¹) ≠ 0 := by norm_num
  rw [worldPosteriorOnly]
  simp [worldEvidenceMass, worldPostWeight, fairPrior, mondayWorldEvidence, univ_world, hZ]
  ring_nf

/--
One-shot global contract on Heads is fair at price = reward / 2.
-/
theorem expectedGlobal_globalHeadsBet :
    expectedGlobal fairPrior (globalHeadsBet price reward) = reward / 2 - price := by
  change ((Finset.univ : Finset World).sum
      (fun w => fairPrior.weight w * globalHeadsBet price reward w))
      = reward / 2 - price
  rw [univ_world]
  simp [globalHeadsBet, fairPrior]
  ring_nf

/--
Repeated local contract on Heads is fair at price = reward / 3.
This is the source of the practical 1/3 in many discussions.
-/
theorem expectedLocalRepeated_localHeadsBet :
    expectedLocalRepeated fairPrior (localHeadsBet price reward) = reward / 2 - (3 * price) / 2 := by
  rw [expectedLocalRepeated, univ_world]
  simp [fairPrior, localHeadsBet, perspectivesInWorld_heads, perspectivesInWorld_tails]
  ring_nf

/--
If the local bet is offered only on Monday, fairness returns to 1/2.
So the 1/3 comes from repeated offer structure, not from awakening alone.
-/
theorem expectedLocalRepeated_mondayOnlyHeadsBet :
    expectedLocalRepeated fairPrior (mondayOnlyHeadsBet price reward) = reward / 2 - price := by
  rw [expectedLocalRepeated, univ_world]
  simp [fairPrior, mondayOnlyHeadsBet, perspectivesInWorld_heads, perspectivesInWorld_tails]
  ring_nf

theorem awakeningCount_heads_given_awake :
    worldPosterior fairPrior awakeningCountSelector awakeEvidence World.heads = (1 : ℝ) / 3 := by
  simpa [awakeningCountSelector] using thirder_heads_given_awake

theorem splitWorldMass_heads_given_awake :
    worldPosterior fairPrior splitWorldMassSelector awakeEvidence World.heads = (1 : ℝ) / 2 := by
  simpa [splitWorldMassSelector] using halfer_heads_given_awake

theorem expectedCentered_awakeningCount_localHeadsBet :
    expectedCentered fairPrior awakeningCountSelector awakeEvidence (localHeadsBet price reward)
      = reward / 3 - price := by
  simp [expectedCentered, evidenceMass, postWeight, jointWeight,
    awakeningCountSelector, awakeEvidence, sees, coarseModel, fairPrior, thirderSelector,
    thirderLocWeight, localHeadsBet, univ_perspective, Centered.worldOf]
  have hcond : (2⁻¹ + (2⁻¹ + 2⁻¹) : ℝ) ≠ 0 := by norm_num
  simp [hcond]
  ring_nf

theorem expectedCentered_splitWorldMass_localHeadsBet :
    expectedCentered fairPrior splitWorldMassSelector awakeEvidence (localHeadsBet price reward)
      = reward / 2 - price := by
  simp [expectedCentered, evidenceMass, postWeight, jointWeight,
    splitWorldMassSelector, awakeEvidence, sees, coarseModel, fairPrior, halferSelector,
    halferLocWeight, localHeadsBet, univ_perspective, Centered.worldOf]
  have hcond : (2⁻¹ + (2⁻¹ * 2⁻¹ + 2⁻¹ * 2⁻¹) : ℝ) ≠ 0 := by norm_num
  simp [hcond]
  ring_nf

theorem sleepingBeauty_bet_faultline :
    expectedGlobal fairPrior (globalHeadsBet ((1 : ℝ) / 2) 1) = 0
    ∧ expectedLocalRepeated fairPrior (localHeadsBet ((1 : ℝ) / 3) 1) = 0
    ∧ expectedLocalRepeated fairPrior (mondayOnlyHeadsBet ((1 : ℝ) / 2) 1) = 0 := by
  constructor
  · simp [expectedGlobal_globalHeadsBet]
  constructor
  · simp [expectedLocalRepeated_localHeadsBet]
  · simp [expectedLocalRepeated_mondayOnlyHeadsBet]

/--
Same ontology, same coarse evidence, different selectors:
the centered posterior itself is underdetermined by the problem statement
until a selector-like completion is chosen.
-/
theorem sleepingBeauty_selector_faultline :
    worldPosterior fairPrior awakeningCountSelector awakeEvidence World.heads
    ≠ worldPosterior fairPrior splitWorldMassSelector awakeEvidence World.heads := by
  rw [awakeningCount_heads_given_awake, splitWorldMass_heads_given_awake]
  norm_num

end SleepingBeauty

end
end Anthropics

