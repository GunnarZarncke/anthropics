import Anthropics.Core

namespace Anthropics
noncomputable section

/-!
# Sleeping Beauty Model (Centered Layer)

This module is the Sleeping Beauty-specific instantiation of the generic framework
from `Anthropics.Core`.

For readers unfamiliar with Lean:
- "worlds" are uncentered possibilities (`heads`, `tails`);
- "perspectives" are centered awakening-states (`HM`, `TM`, `TT`);
- a `Selector` is the explicit anthropic ingredient that says how centered states
  are weighted inside each world.

The purpose of this file is to make the selector choice explicit and then prove the
resulting centered posteriors for the standard evidence events (`awake`, `monday`).
-/

/-
  Sleeping Beauty
-/
namespace SleepingBeauty

inductive World
| heads
| tails
deriving DecidableEq, Repr

instance : Fintype World where
  elems := {World.heads, World.tails}
  complete := by
    intro w
    cases w <;> simp

inductive Day
| monday
| tuesday
deriving DecidableEq, Repr

instance : Fintype Day where
  elems := {Day.monday, Day.tuesday}
  complete := by
    intro d
    cases d <;> simp

/--
Centered perspectives:
- HM = heads monday awakening
- TM = tails monday awakening
- TT = tails tuesday awakening
There is no heads tuesday awakening.
-/
inductive Perspective
| HM
| TM
| TT
deriving DecidableEq, Repr

instance : Fintype Perspective where
  elems := {Perspective.HM, Perspective.TM, Perspective.TT}
  complete := by
    intro p
    cases p <;> simp

instance : Centered World Perspective where
  worldOf
  | Perspective.HM => World.heads
  | Perspective.TM => World.tails
  | Perspective.TT => World.tails

/--
Internal observations.
Beauty without day-memory only observes "awake_no_day".
If told the day, she can observe monday_obs / tuesday_obs.
-/
inductive Obs
| awake_no_day
| monday_obs
| tuesday_obs
deriving DecidableEq, Repr

instance : Fintype Obs where
  elems := {Obs.awake_no_day, Obs.monday_obs, Obs.tuesday_obs}
  complete := by
    intro o
    cases o <;> simp

/-- Coarse observation map: the standard awakening-with-amnesia case. -/
def coarseModel : Model World Perspective Obs where
  obs := fun _ => Obs.awake_no_day

/-- Refined observation map: if Beauty is told the day upon awakening. -/
def fineModel : Model World Perspective Obs where
  obs
  | Perspective.HM => Obs.monday_obs
  | Perspective.TM => Obs.monday_obs
  | Perspective.TT => Obs.tuesday_obs

/-- Fair coin prior. -/
def fairPrior : WorldPrior World where
  weight
  | World.heads => (1 : ℝ) / 2
  | World.tails => (1 : ℝ) / 2
  nonneg := by
    intro w
    cases w <;> norm_num
  nonzero_total := by
    simpa using
      (Finset.sum_pos' (s := (Finset.univ : Finset World))
        (f := fun w => match w with | World.heads => (2 : ℝ)⁻¹ | World.tails => (2 : ℝ)⁻¹)
        (by
          intro w hw
          cases w <;> norm_num)
        ⟨World.heads, by simp, by norm_num⟩)

/-!
## Theory A: Centered Awakening-Count

This is the thirder-like centered rule: each actual awakening gets equal local
weight (`1`) inside its world.
-/

/-
  Theory 1: "Centered-conditioning / thirder-like"
  Each actual awakening gets equal within-world local weight 1.
  So tails gets twice as much total centered mass as heads.
-/
def thirderLocWeight (w : World) (p : Perspective) : ℝ :=
  if Centered.worldOf p = w then 1 else 0

def thirderSelector : Selector World Perspective where
  locWeight := thirderLocWeight
  nonneg := by
    intro w p
    by_cases h : Centered.worldOf p = w <;> simp [thirderLocWeight, h]
  supports_center := by
    intro w p h
    simp [thirderLocWeight, h]

/-!
## Theory B: Centered Split-World-Mass

This is a halfer-like centered rule: each world has fixed total local mass, then
that mass is split over centered states in the world.

In this model:
- heads has one centered state, so it gets local weight `1`;
- tails has two centered states, so each gets local weight `1/2`.
-/

/-
  Theory 2: "Halfer-like"
  Keep world posterior tied to uncentered world prior when the coarse evidence
  is guaranteed in each world. Then distribute uniformly inside the world.
  Concretely:
    heads world has total local mass 1
    tails world has total local mass 1 split over its two awakenings.
-/
def halferLocWeight (w : World) (p : Perspective) : ℝ :=
  if Centered.worldOf p = w then
    match w with
    | World.heads => 1
    | World.tails => (1 : ℝ) / 2
  else 0

def halferSelector : Selector World Perspective where
  locWeight := halferLocWeight
  nonneg := by
    intro w p
    by_cases hp : Centered.worldOf p = w
    · simp [halferLocWeight, hp]
      cases w <;> norm_num
    · simp [halferLocWeight, hp]
  supports_center := by
    intro w p h
    simp [halferLocWeight, h]

/-- Standard coarse awakening evidence. -/
def awakeEvidence : Evidence Perspective :=
  sees coarseModel Obs.awake_no_day

/-- Monday evidence in the refined model. -/
def mondayEvidence : Evidence Perspective :=
  sees fineModel Obs.monday_obs

/-!
### Common Theory Positions and Their Formalization

This file models *centered-conditioning* positions via `Selector`.
To avoid ambiguity, theorem names below explicitly include `centered`.

- `thirderSelector` / `thirderLocWeight`:
  equal local mass to each awakening in a world (`1` for each centered state).
  This gives the canonical centered-thirder results.

- `halferSelector` / `halferLocWeight`:
  world mass split uniformly across centered states in each world
  (`heads`: one centered state gets `1`; `tails`: two centered states get `1/2` each).
  This is a *centered split-world-mass* model.

Important: many "halfer" discussions are *world-level* claims (about uncentered
world credences). Those are modeled selector-free in `Anthropics/SleepingBeauty.lean`
via `worldPosteriorOnly`, not by `halferSelector`.
-/

private lemma univ_world :
    (Finset.univ : Finset World) = {World.heads, World.tails} := by
  ext w
  cases w <;> simp

private lemma univ_perspective :
    (Finset.univ : Finset Perspective) = {Perspective.HM, Perspective.TM, Perspective.TT} := by
  ext p
  cases p <;> simp

private lemma evidenceMass_thirder_awake :
    evidenceMass fairPrior thirderSelector awakeEvidence = (3 : ℝ) / 2 := by
  rw [evidenceMass, univ_perspective]
  simp [postWeight, jointWeight, awakeEvidence, sees, coarseModel,
    fairPrior, thirderSelector, thirderLocWeight, Centered.worldOf]
  norm_num

private lemma headsNumerator_thirder_awake :
    worldMassNumerator fairPrior thirderSelector awakeEvidence World.heads = (1 : ℝ) / 2 := by
  rw [worldMassNumerator, univ_perspective]
  rw [Finset.sum_filter]
  simp [postWeight, jointWeight, awakeEvidence, sees, coarseModel,
    fairPrior, thirderSelector, thirderLocWeight, Centered.worldOf]

private lemma evidenceMass_splitWorldMass_awake :
    evidenceMass fairPrior halferSelector awakeEvidence = (1 : ℝ) := by
  rw [evidenceMass, univ_perspective]
  simp [postWeight, jointWeight, awakeEvidence, sees, coarseModel,
    fairPrior, halferSelector, halferLocWeight, Centered.worldOf]
  norm_num

private lemma headsNumerator_splitWorldMass_awake :
    worldMassNumerator fairPrior halferSelector awakeEvidence World.heads = (1 : ℝ) / 2 := by
  rw [worldMassNumerator, univ_perspective]
  rw [Finset.sum_filter]
  simp [postWeight, jointWeight, awakeEvidence, sees, coarseModel,
    fairPrior, halferSelector, halferLocWeight, Centered.worldOf]

private lemma evidenceMass_thirder_monday :
    evidenceMass fairPrior thirderSelector mondayEvidence = (1 : ℝ) := by
  rw [evidenceMass, univ_perspective]
  simp [postWeight, jointWeight, mondayEvidence, sees, fineModel,
    fairPrior, thirderSelector, thirderLocWeight, Centered.worldOf]
  norm_num

private lemma headsNumerator_thirder_monday :
    worldMassNumerator fairPrior thirderSelector mondayEvidence World.heads = (1 : ℝ) / 2 := by
  rw [worldMassNumerator, univ_perspective]
  rw [Finset.sum_filter]
  simp [postWeight, jointWeight, mondayEvidence, sees, fineModel,
    fairPrior, thirderSelector, thirderLocWeight, Centered.worldOf]

private lemma evidenceMass_splitWorldMass_monday :
    evidenceMass fairPrior halferSelector mondayEvidence = (3 : ℝ) / 4 := by
  rw [evidenceMass, univ_perspective]
  simp [postWeight, jointWeight, mondayEvidence, sees, fineModel,
    fairPrior, halferSelector, halferLocWeight, Centered.worldOf]
  norm_num

private lemma headsNumerator_splitWorldMass_monday :
    worldMassNumerator fairPrior halferSelector mondayEvidence World.heads = (1 : ℝ) / 2 := by
  rw [worldMassNumerator, univ_perspective]
  rw [Finset.sum_filter]
  simp [postWeight, jointWeight, mondayEvidence, sees, fineModel,
    fairPrior, halferSelector, halferLocWeight, Centered.worldOf]

/-
  These are the key target results.

  Under coarse awakening:
  - thirderSelector yields P(heads | awake) = 1/3
  - halferSelector  yields P(heads | awake) = 1/2

  Under refined monday evidence:
  - thirderSelector gives P(heads | monday) = 1/2
  - splitWorldMass centered selector gives P(heads | monday) = 2/3
    (because centered tails-Monday carries only half the tails local mass).
-/
/-!
## Main centered posterior results

Theorems in this section are stated with `centered` in their names to emphasize
that they are selector-dependent centered updates rather than world-only updates.
-/

theorem thirder_centered_heads_given_awake :
    worldPosterior fairPrior thirderSelector awakeEvidence World.heads = (1 : ℝ) / 3 := by
  /-
    Calculation:
      HM: 1/2
      TM: 1/2
      TT: 1/2
    total = 3/2
    heads = (1/2) / (3/2) = 1/3
  -/
  have hZ : evidenceMass fairPrior thirderSelector awakeEvidence ≠ 0 := by
    rw [evidenceMass_thirder_awake]
    norm_num
  rw [worldPosterior_eq_worldPosteriorNZ (hZ := hZ)]
  rw [worldPosteriorNZ, headsNumerator_thirder_awake, evidenceMass_thirder_awake]
  ring_nf

theorem splitWorldMass_centered_heads_given_awake :
    worldPosterior fairPrior halferSelector awakeEvidence World.heads = (1 : ℝ) / 2 := by
  /-
    Calculation:
      HM: 1/2 * 1   = 1/2
      TM: 1/2 * 1/2 = 1/4
      TT: 1/2 * 1/2 = 1/4
    total = 1
    heads = 1/2
  -/
  have hZ : evidenceMass fairPrior halferSelector awakeEvidence ≠ 0 := by
    rw [evidenceMass_splitWorldMass_awake]
    norm_num
  rw [worldPosterior_eq_worldPosteriorNZ (hZ := hZ)]
  rw [worldPosteriorNZ, headsNumerator_splitWorldMass_awake, evidenceMass_splitWorldMass_awake]
  ring_nf

theorem thirder_centered_heads_given_monday :
    worldPosterior fairPrior thirderSelector mondayEvidence World.heads = (1 : ℝ) / 2 := by
  /-
    Only HM and TM remain:
      HM = 1/2, TM = 1/2
  -/
  have hZ : evidenceMass fairPrior thirderSelector mondayEvidence ≠ 0 := by
    rw [evidenceMass_thirder_monday]
    norm_num
  rw [worldPosterior_eq_worldPosteriorNZ (hZ := hZ)]
  rw [worldPosteriorNZ, headsNumerator_thirder_monday, evidenceMass_thirder_monday]
  ring_nf

theorem splitWorldMass_centered_heads_given_monday :
    worldPosterior fairPrior halferSelector mondayEvidence World.heads = (2 : ℝ) / 3 := by
  have hZ : evidenceMass fairPrior halferSelector mondayEvidence ≠ 0 := by
    rw [evidenceMass_splitWorldMass_monday]
    norm_num
  rw [worldPosterior_eq_worldPosteriorNZ (hZ := hZ)]
  rw [worldPosteriorNZ, headsNumerator_splitWorldMass_monday, evidenceMass_splitWorldMass_monday]
  ring_nf

/- Backward-compatible theorem names (legacy). -/
theorem thirder_heads_given_awake :
    worldPosterior fairPrior thirderSelector awakeEvidence World.heads = (1 : ℝ) / 3 := by
  simpa using thirder_centered_heads_given_awake

theorem halfer_heads_given_awake :
    worldPosterior fairPrior halferSelector awakeEvidence World.heads = (1 : ℝ) / 2 := by
  simpa using splitWorldMass_centered_heads_given_awake

theorem thirder_heads_given_monday :
    worldPosterior fairPrior thirderSelector mondayEvidence World.heads = (1 : ℝ) / 2 := by
  simpa using thirder_centered_heads_given_monday

theorem halfer_heads_given_monday :
    worldPosterior fairPrior halferSelector mondayEvidence World.heads = (2 : ℝ) / 3 := by
  simpa using splitWorldMass_centered_heads_given_monday

end SleepingBeauty

namespace FaultLines

open SleepingBeauty

theorem same_prior_same_evidence_different_posteriors :
    worldPosterior fairPrior thirderSelector awakeEvidence World.heads
    ≠
    worldPosterior fairPrior halferSelector awakeEvidence World.heads := by
  rw [thirder_heads_given_awake, halfer_heads_given_awake]
  norm_num

end FaultLines

end
end Anthropics
