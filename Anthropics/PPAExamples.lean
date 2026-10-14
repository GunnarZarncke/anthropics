import Anthropics.PPA
import Anthropics.SleepingBeautyModel

open Classical
open BigOperators

namespace Anthropics
noncomputable section

/-!
# PPA Case Studies

Two instantiations of `Anthropics.PPA`:

1. **Sleeping Beauty, coin vs. digit of pi.** The worlds, prior and evidence are those of
   `SleepingBeautyModel`; only the parameter/process split differs.
   - A real coin is *process*: the PPA reduces to the SIA, `P(heads | awake) = 1/3`.
   - The parity of the googolth digit of pi is a *parameter*: the PPA reduces to the SSA,
     `P(heads | awake) = 1/2` and `P(tuesday | awake) = 1/4`.

2. **A finite Basic Model ("grid universe").** The parameter is the propensity for life
   (how many blue-pixel chains the grid starts). The process is how long each chain runs.
   Conditioning on "I am the first pixel of my chain":
   - SIA: no Doomsday shift, but presumptuous: `P(high propensity) = 2/3`;
   - SSA: not presumptuous, but Doomsday: `P(my chain is long) = 13/35 < 1/2`;
   - PPA: neither: both credences stay at the prior `1/2`.
-/

namespace SleepingBeauty

/-- The coin is a genuinely random process: there are no parameters. -/
def coinIsProcess : World → Unit := fun _ => ()

/-- The pi-digit variant: heads/tails is a fixed but unknown fact, i.e. a parameter. -/
def piDigitIsParameter : World → World := id

/-- Centered proposition: "today is Tuesday". -/
def isTuesday : Evidence Perspective := fun p => p = Perspective.TT

private lemma univ_perspective' :
    (Finset.univ : Finset Perspective) = {Perspective.HM, Perspective.TM, Perspective.TT} := by
  ext p
  cases p <;> simp

private lemma observerCount_eq (w : World) :
    observerCount Perspective w = match w with | World.heads => 1 | World.tails => 2 := by
  unfold observerCount
  rw [univ_perspective']
  cases w <;> simp [Finset.filter_insert, Finset.filter_singleton, Centered.worldOf]

/-- The generic SIA selector agrees with the thirder (awakening-count) selector. -/
theorem sia_jointWeight_eq_thirder (p : Perspective) :
    jointWeight fairPrior (siaSelector (W := World)) p = jointWeight fairPrior thirderSelector p := by
  cases p <;> simp [jointWeight, siaSelector, thirderSelector, thirderLocWeight]

private lemma ppa_coin_eq_thirder (E : Evidence Perspective) (w : World) :
    worldPosterior fairPrior (ppaSelector fairPrior coinIsProcess) E w
      = worldPosterior fairPrior thirderSelector E w := by
  rw [ppa_worldPosterior_eq_sia]
  exact worldPosterior_eq_of_jointWeight_scale fairPrior 1 one_ne_zero
    (fun p => by rw [one_mul, sia_jointWeight_eq_thirder]) E w

/-- The generic SSA selector agrees with the split-world-mass (halfer) selector. -/
theorem ssa_jointWeight_eq_halfer (p : Perspective) :
    jointWeight fairPrior (ssaSelector (W := World)) p = jointWeight fairPrior halferSelector p := by
  cases p <;>
    simp [jointWeight, ssaSelector, halferSelector, halferLocWeight, observerCount_eq,
      Centered.worldOf]

theorem ppa_coin_heads_given_awake :
    worldPosterior fairPrior (ppaSelector fairPrior coinIsProcess) awakeEvidence World.heads
      = 1 / 3 := by
  rw [ppa_coin_eq_thirder]
  exact thirder_centered_heads_given_awake

theorem ppa_coin_heads_given_monday :
    worldPosterior fairPrior (ppaSelector fairPrior coinIsProcess) mondayEvidence World.heads
      = 1 / 2 := by
  rw [ppa_coin_eq_thirder]
  exact thirder_centered_heads_given_monday

private lemma ppa_pi_eq_halfer (E : Evidence Perspective) (w : World) :
    worldPosterior fairPrior (ppaSelector fairPrior piDigitIsParameter) E w
      = worldPosterior fairPrior halferSelector E w := by
  rw [ppa_worldPosterior_eq_ssa _ piDigitIsParameter Function.injective_id]
  exact worldPosterior_eq_of_jointWeight_scale fairPrior 1 one_ne_zero
    (fun p => by rw [one_mul, ssa_jointWeight_eq_halfer]) E w

theorem ppa_pi_heads_given_awake :
    worldPosterior fairPrior (ppaSelector fairPrior piDigitIsParameter) awakeEvidence World.heads
      = 1 / 2 := by
  rw [ppa_pi_eq_halfer]
  exact splitWorldMass_centered_heads_given_awake

theorem ppa_pi_heads_given_monday :
    worldPosterior fairPrior (ppaSelector fairPrior piDigitIsParameter) mondayEvidence World.heads
      = 2 / 3 := by
  rw [ppa_pi_eq_halfer]
  exact splitWorldMass_centered_heads_given_monday

theorem ppa_coin_tuesday_given_awake :
    centeredPosterior fairPrior (ppaSelector fairPrior coinIsProcess) awakeEvidence isTuesday
      = 1 / 3 := by
  rw [ppa_centeredPosterior_eq_sia]
  simp [centeredPosterior, evidenceMass, postWeight, jointWeight_sia, univ_perspective',
    awakeEvidence, sees, coarseModel, isTuesday, fairPrior, Centered.worldOf]
  norm_num

/--
"The possibility of Tuesday is nested within the possibility of an odd digit -
one can only ever compute a 25% chance."
-/
theorem ppa_pi_tuesday_given_awake :
    centeredPosterior fairPrior (ppaSelector fairPrior piDigitIsParameter) awakeEvidence isTuesday
      = 1 / 4 := by
  rw [ppa_centeredPosterior_eq_ssa _ piDigitIsParameter Function.injective_id]
  simp [centeredPosterior, evidenceMass, postWeight, jointWeight_ssa, univ_perspective',
    awakeEvidence, sees, coarseModel, isTuesday, fairPrior, observerCount_eq, Centered.worldOf]
  norm_num

end SleepingBeauty

namespace FaultLines

open SleepingBeauty

/--
The PPA's extra degree of freedom: same worlds, same prior, same evidence, but declaring
the heads/tails variable a parameter rather than process changes the posterior.
-/
theorem ppa_parameter_choice_matters :
    worldPosterior fairPrior (ppaSelector fairPrior coinIsProcess) awakeEvidence World.heads
      ≠
    worldPosterior fairPrior (ppaSelector fairPrior piDigitIsParameter) awakeEvidence World.heads
    := by
  rw [ppa_coin_heads_given_awake, ppa_pi_heads_given_awake]
  norm_num

end FaultLines

/-!
## A finite Basic Model

A minimal "grid universe". The grid's propensity for life is a parameter (prior 1/2
each):
- `low`: the grid starts one blue-pixel chain;
- `high`: the grid starts two chains.

Each chain independently runs for 1 or 2 pixels with probability 1/2 each (process).
Observers are the blue pixels, named `world_chainRank`; e.g. `high12_b2` is the second
pixel of chain `b` in the world where chain `a` has length 1 and chain `b` length 2.
-/

namespace BasicModel

/-- Parameter: the propensity for life. -/
inductive Propensity
| low
| high
deriving DecidableEq, Repr

/-- A world fixes the propensity and the realized chain lengths. -/
inductive World
| low1 | low2
| high11 | high12 | high21 | high22
deriving DecidableEq, Repr, Fintype

def propensity : World → Propensity
| .low1 | .low2 => .low
| _ => .high

/-- Universe prior: fair propensity, then fair chain lengths. -/
def priorWeight : World → ℝ
| .low1 | .low2 => 1 / 4
| _ => 1 / 8

lemma univ_world :
    (Finset.univ : Finset World)
      = {.low1, .low2, .high11, .high12, .high21, .high22} := by
  ext w
  cases w <;> simp

def prior : WorldPrior World where
  weight := priorWeight
  nonneg := by
    intro w
    cases w <;> norm_num [priorWeight]
  nonzero_total := by
    rw [univ_world]
    simp [priorWeight]
    norm_num

/-- Blue pixels (observers). -/
inductive Pixel
| low1_a1
| low2_a1 | low2_a2
| high11_a1 | high11_b1
| high12_a1 | high12_b1 | high12_b2
| high21_a1 | high21_a2 | high21_b1
| high22_a1 | high22_a2 | high22_b1 | high22_b2
deriving DecidableEq, Repr, Fintype

instance : Centered World Pixel where
  worldOf
  | .low1_a1 => .low1
  | .low2_a1 | .low2_a2 => .low2
  | .high11_a1 | .high11_b1 => .high11
  | .high12_a1 | .high12_b1 | .high12_b2 => .high12
  | .high21_a1 | .high21_a2 | .high21_b1 => .high21
  | .high22_a1 | .high22_a2 | .high22_b1 | .high22_b2 => .high22

/-- Position of the pixel in its chain (birth rank). -/
def rank : Pixel → ℕ
| .low2_a2 | .high12_b2 | .high21_a2 | .high22_a2 | .high22_b2 => 2
| _ => 1

/-- Total length of the pixel's own chain (its species' longevity). -/
def chainLength : Pixel → ℕ
| .low1_a1 | .high11_a1 | .high11_b1 | .high12_a1 | .high21_b1 => 1
| _ => 2

/-- Evidence: "no blue pixel above me", i.e. I am the first of my chain. -/
def firstOfChain : Evidence Pixel := fun p => rank p = 1

/-- No evidence beyond existing as an observer. -/
def exists_ : Evidence Pixel := fun _ => True

/-- Centered proposition: "my world has high propensity for life". -/
def highPropensity : Evidence Pixel :=
  fun p => propensity (Centered.worldOf p) = .high

/-- Centered proposition: "my chain will be long". -/
def longChain : Evidence Pixel := fun p => chainLength p = 2

lemma univ_pixel :
    (Finset.univ : Finset Pixel)
      = {.low1_a1, .low2_a1, .low2_a2, .high11_a1, .high11_b1,
         .high12_a1, .high12_b1, .high12_b2, .high21_a1, .high21_a2, .high21_b1,
         .high22_a1, .high22_a2, .high22_b1, .high22_b2} := by
  ext p
  cases p <;> simp

def size : World → ℕ
| .low1 => 1
| .low2 | .high11 => 2
| .high12 | .high21 => 3
| .high22 => 4

lemma observerCount_eq (w : World) : observerCount Pixel w = size w := by
  unfold observerCount
  rw [univ_pixel]
  cases w <;> simp [Finset.filter_insert, Finset.filter_singleton, Centered.worldOf, size]

lemma expectedObservers_eq (θ : Propensity) :
    expectedObservers Pixel prior propensity θ
      = match θ with | .low => 3 / 2 | .high => 3 := by
  unfold expectedObservers liveObserverMass liveParamMass liveWorlds
  rw [univ_world]
  cases θ <;>
    simp [Finset.filter_insert, Finset.filter_singleton, observerCount_eq, size, propensity,
      prior, priorWeight] <;>
    norm_num

/-- PPA joint weight in closed form. -/
lemma jointWeight_ppa_eq (p : Pixel) :
    jointWeight prior (ppaSelector prior propensity) p
      = priorWeight (Centered.worldOf p)
          / (match propensity (Centered.worldOf p) with | .low => 3 / 2 | .high => 3) := by
  rw [jointWeight_ppa, expectedObservers_eq, div_eq_mul_inv]
  rfl

/-! ### SIA: presumptuous, but no Doomsday -/

theorem sia_high_propensity :
    centeredPosterior prior siaSelector exists_ highPropensity = 2 / 3 := by
  simp [centeredPosterior, evidenceMass, postWeight, jointWeight_sia, univ_pixel,
    exists_, highPropensity, propensity, prior, priorWeight, Centered.worldOf]
  norm_num

theorem sia_high_propensity_given_first :
    centeredPosterior prior siaSelector firstOfChain highPropensity = 2 / 3 := by
  simp [centeredPosterior, evidenceMass, postWeight, jointWeight_sia, univ_pixel,
    firstOfChain, rank, highPropensity, propensity, prior, priorWeight, Centered.worldOf]
  norm_num

theorem sia_long_given_first :
    centeredPosterior prior siaSelector firstOfChain longChain = 1 / 2 := by
  simp [centeredPosterior, evidenceMass, postWeight, jointWeight_sia, univ_pixel,
    firstOfChain, rank, longChain, chainLength, prior, priorWeight, Centered.worldOf]
  norm_num

/-! ### SSA: not presumptuous, but Doomsday -/

theorem ssa_high_propensity :
    centeredPosterior prior ssaSelector exists_ highPropensity = 1 / 2 := by
  simp [centeredPosterior, evidenceMass, postWeight, jointWeight_ssa, univ_pixel,
    observerCount_eq, size, exists_, highPropensity, propensity, prior, priorWeight,
    Centered.worldOf]
  norm_num

theorem ssa_high_propensity_given_first :
    centeredPosterior prior ssaSelector firstOfChain highPropensity = 17 / 35 := by
  simp [centeredPosterior, evidenceMass, postWeight, jointWeight_ssa, univ_pixel,
    observerCount_eq, size, firstOfChain, rank, highPropensity, propensity, prior,
    priorWeight, Centered.worldOf]
  norm_num

/-- Doomsday: learning you are early makes a short-lived species more likely. -/
theorem ssa_long_given_first :
    centeredPosterior prior ssaSelector firstOfChain longChain = 13 / 35 := by
  simp [centeredPosterior, evidenceMass, postWeight, jointWeight_ssa, univ_pixel,
    observerCount_eq, size, firstOfChain, rank, longChain, chainLength, prior, priorWeight,
    Centered.worldOf]
  norm_num

/-! ### PPA: neither -/

theorem ppa_high_propensity :
    centeredPosterior prior (ppaSelector prior propensity) exists_ highPropensity = 1 / 2 := by
  simp [centeredPosterior, evidenceMass, postWeight, jointWeight_ppa_eq, univ_pixel,
    exists_, highPropensity, propensity, priorWeight, Centered.worldOf]
  norm_num

theorem ppa_high_propensity_given_first :
    centeredPosterior prior (ppaSelector prior propensity) firstOfChain highPropensity
      = 1 / 2 := by
  simp [centeredPosterior, evidenceMass, postWeight, jointWeight_ppa_eq, univ_pixel,
    firstOfChain, rank, highPropensity, propensity, priorWeight, Centered.worldOf]
  norm_num

theorem ppa_long_given_first :
    centeredPosterior prior (ppaSelector prior propensity) firstOfChain longChain = 1 / 2 := by
  simp [centeredPosterior, evidenceMass, postWeight, jointWeight_ppa_eq, univ_pixel,
    firstOfChain, rank, longChain, chainLength, propensity, priorWeight, Centered.worldOf]
  norm_num

/-- Summary: SIA is presumptuous, SSA gives Doomsday, PPA does neither. -/
theorem basicModel_summary :
    centeredPosterior prior siaSelector exists_ highPropensity > 1 / 2 ∧
    centeredPosterior prior ssaSelector firstOfChain longChain < 1 / 2 ∧
    centeredPosterior prior (ppaSelector prior propensity) exists_ highPropensity = 1 / 2 ∧
    centeredPosterior prior (ppaSelector prior propensity) firstOfChain longChain = 1 / 2 := by
  refine ⟨?_, ?_, ppa_high_propensity, ppa_long_given_first⟩
  · rw [sia_high_propensity]; norm_num
  · rw [ssa_long_given_first]; norm_num

end BasicModel

end
end Anthropics
