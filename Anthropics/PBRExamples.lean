import Anthropics.PBR
import Anthropics.PPAExamples

open Classical
open BigOperators

namespace Anthropics
noncomputable section

/-!
# PBR Case Studies

The examples of dadadarren's *"The First-Person Perspective Is Not A Random Sample"*:

1. **Sleeping Beauty: double-halving.** `P(heads | awake) = 1/2` and
   `P(heads | Monday) = 1/2`, derived from the existing `SleepingBeauty` model with no
   selector. "Is it Tuesday now?" has no value, and selectors can make it anything
   (thirder `1/3` and halfer `1/4` are two arbitrary picks).
2. **Fission.** "Is my left side the old one?" has no value. SSA and SIA both say `1/2`,
   "the controversial answer".
3. **Repeated fission.** After `n` splits, the random-sample probability that a copy was `L`
   every time is `1/2^n`. The first-person "I was `L` every time" has no value: no process
   decides which copy I am, so there is no long-run frequency.
4. **Hats.** Ten hats, one white, assigned in the dark: `P(I got the white hat) = 1/10`.
   This is about the assignment process. The first person is a fixed index, nothing is
   self-locating, and every selector theory agrees. The other nine need not be in the model.
5. **Incubator.** Fixed creation per room: "I am in room 53" has no value (SSA says `1/100`).
   Random assignment of people to rooms: `1/100`.
-/

/-!
## Sleeping Beauty
-/

namespace SleepingBeauty

def heads : Evidence Perspective := fun p => Centered.worldOf p = World.heads

private lemma univ_world' : (Finset.univ : Finset World) = {World.heads, World.tails} := by
  ext w
  cases w <;> simp

lemma worldContent_awake (w : World) : worldContent awakeEvidence w := by
  cases w
  · exact ⟨Perspective.HM, rfl, rfl⟩
  · exact ⟨Perspective.TM, rfl, rfl⟩

lemma worldContent_monday (w : World) : worldContent mondayEvidence w := by
  cases w
  · exact ⟨Perspective.HM, rfl, rfl⟩
  · exact ⟨Perspective.TM, rfl, rfl⟩

/-- Waking up tells Beauty nothing about the coin: *she* wakes up either way. -/
theorem pbr_heads_given_awake : pbrCredence fairPrior awakeEvidence heads = some (1 / 2) := by
  show pbrCredence fairPrior awakeEvidence (fun p => Centered.worldOf p = World.heads) = _
  rw [pbrCredence_world]
  simp [worldPosteriorOnly, worldEvidenceMass, worldPostWeight, worldContent_awake, univ_world',
    fairPrior]
  norm_num

/--
**Double-halving.** Learning it is Monday does not move her off `1/2` either: a Monday
awakening of *hers* exists in both worlds.
-/
theorem pbr_heads_given_monday : pbrCredence fairPrior mondayEvidence heads = some (1 / 2) := by
  show pbrCredence fairPrior mondayEvidence (fun p => Centered.worldOf p = World.heads) = _
  rw [pbrCredence_world]
  simp [worldPosteriorOnly, worldEvidenceMass, worldPostWeight, worldContent_monday,
    univ_world', fairPrior]
  norm_num

/-- "Is it Tuesday *now*?" asks which of the two tails awakenings is the current one. -/
theorem tuesday_selfLocating : SelfLocating fairPrior awakeEvidence isTuesday :=
  ⟨Perspective.TT, Perspective.TM, rfl, by norm_num [fairPrior, Centered.worldOf], rfl, rfl,
    rfl, by simp [isTuesday]⟩

theorem pbr_tuesday_no_value : pbrCredence fairPrior awakeEvidence isTuesday = none := by
  rw [pbrCredence, if_pos tuesday_selfLocating]

/--
Any value for "today is Tuesday" can be produced by some selector. The PPA examples show two
of them: `1/3` (`ppa_coin_tuesday_given_awake`) and `1/4` (`ppa_pi_tuesday_given_awake`).
-/
theorem tuesday_any_value (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ σ : Selector World Perspective, centeredPosterior fairPrior σ awakeEvidence isTuesday = t :=
  selfLocating_selector_arbitrary tuesday_selfLocating t ht0 ht1

end SleepingBeauty

/-!
## Fission
-/

namespace Fission

inductive World
| afterSplit
deriving DecidableEq, Repr, Fintype

instance : Nonempty World := ⟨.afterSplit⟩

/-- `L` keeps yesterday's left half; `R` keeps yesterday's right half. -/
inductive Copy
| L
| R
deriving DecidableEq, Repr, Fintype

instance : Centered World Copy := ⟨fun _ => .afterSplit⟩

def prior : WorldPrior World := uniformPrior World

/-- Both copies wake up with the same memories: indiscernible evidence. -/
def awake : Evidence Copy := fun _ => True

/-- "My left side is the same old part from yesterday." -/
def isL : Evidence Copy := fun c => c = .L

lemma univ_copy : (Finset.univ : Finset Copy) = {.L, .R} := by
  ext c
  cases c <;> simp

lemma observerCount_eq (w : World) : observerCount Copy w = 2 := by
  unfold observerCount
  rw [univ_copy]
  cases w
  simp [Finset.filter_insert, Finset.filter_singleton, Centered.worldOf]

theorem isL_selfLocating : SelfLocating prior awake isL :=
  ⟨.L, .R, rfl, by norm_num [prior, uniformPrior], trivial, trivial, rfl, by simp [isL]⟩

/-- **"There is no way to assign any probability to 'I am L'."** -/
theorem fission_no_value : pbrCredence prior awake isL = none := by
  rw [pbrCredence, if_pos isL_selfLocating]

theorem fission_any_value (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ σ : Selector World Copy, centeredPosterior prior σ awake isL = t :=
  selfLocating_selector_arbitrary isL_selfLocating t ht0 ht1

/-- The controversial answer: SSA treats "I" as a random sample and says `1/2`. -/
theorem fission_ssa : centeredPosterior prior ssaSelector awake isL = 1 / 2 := by
  simp [centeredPosterior, evidenceMass, postWeight, jointWeight_ssa, univ_copy,
    observerCount_eq, awake, isL, prior, uniformPrior]

/-- SIA also says `1/2`. -/
theorem fission_sia : centeredPosterior prior siaSelector awake isL = 1 / 2 := by
  simp [centeredPosterior, evidenceMass, postWeight, jointWeight_sia, univ_copy, awake, isL,
    prior, uniformPrior]

end Fission

/-!
## Repeated fission: no long-run frequency
-/

namespace RepeatedFission

inductive World
| afterSplits
deriving DecidableEq, Repr, Fintype

instance : Nonempty World := ⟨.afterSplits⟩

/-- After `n` splits a copy is identified by its history: `true` at round `i` means `L`. -/
instance (n : ℕ) : Centered World (Fin n → Bool) := ⟨fun _ => .afterSplits⟩

def prior : WorldPrior World := uniformPrior World

def awake (n : ℕ) : Evidence (Fin n → Bool) := fun _ => True

/-- "I was `L` in every round." -/
def alwaysL (n : ℕ) : Evidence (Fin n → Bool) := fun c => c = fun _ => true

lemma observerCount_eq (n : ℕ) (w : World) : observerCount (Fin n → Bool) w = 2 ^ n := by
  unfold observerCount
  cases w
  simp [Centered.worldOf]

theorem alwaysL_selfLocating {n : ℕ} (hn : 0 < n) : SelfLocating prior (awake n) (alwaysL n) :=
  ⟨fun _ => true, fun _ => false, rfl, by norm_num [prior, uniformPrior], trivial, trivial, rfl,
    fun h => by simpa using congrFun h ⟨0, hn⟩⟩

/-- No process decides which copy I am, so "I was always `L`" has no value. -/
theorem repeated_no_value {n : ℕ} (hn : 0 < n) : pbrCredence prior (awake n) (alwaysL n) = none := by
  rw [pbrCredence, if_pos (alwaysL_selfLocating hn)]

/--
The random-sample question has an answer: a uniformly sampled copy was `L` every time with
probability `1/2^n`. "But that is a different question."
-/
theorem random_sample_alwaysL (n : ℕ) :
    centeredPosterior prior ssaSelector (awake n) (alwaysL n) = 1 / 2 ^ n := by
  simp [centeredPosterior, evidenceMass, postWeight, jointWeight_ssa, observerCount_eq, awake,
    alwaysL, prior, uniformPrior]

end RepeatedFission

/-!
## Hats: a first-person probability about a real process
-/

namespace Hats

/-- Who got the white hat. I am person `0`. -/
abbrev World := Fin 10

def prior : WorldPrior World := uniformPrior World

def inTheRoom : Evidence (Me World) := fun _ => True

/-- "I got the white hat." -/
def whiteHat : Evidence (Me World) := fun m => m.world = 0

/-- **`P(I got the white hat) = 1/10`.** The uncertainty is about the hat assignment. -/
theorem hat_credence : pbrCredence prior inTheRoom whiteHat = some (1 / 10) := by
  rw [pbrCredence, if_neg (not_selfLocating_of_firstPerson (firstPerson_me World))]
  simp [worldEvidenceMass, worldPostWeight, worldLift, worldContent, prior, uniformPrior,
    inTheRoom, whiteHat]

/-- No reference class dispute: SIA and SSA agree with PBR. -/
theorem hat_sia_ssa :
    centeredPosterior prior siaSelector inTheRoom whiteHat = 1 / 10 ∧
    centeredPosterior prior ssaSelector inTheRoom whiteHat = 1 / 10 := by
  have h := hat_credence
  rw [pbr_eq_sia (firstPerson_me World)] at h
  have hsia : centeredPosterior prior siaSelector inTheRoom whiteHat = 1 / 10 :=
    Option.some.inj h
  exact ⟨hsia, (sia_eq_ssa_of_firstPerson (firstPerson_me World) _ _ _).symm.trans hsia⟩

end Hats

/-!
## Incubator: fixed creation vs. random assignment
-/

namespace Incubator

inductive World
| created
deriving DecidableEq, Repr, Fintype

instance : Nonempty World := ⟨.created⟩

/-- Fixed creation: one person is created in each room `0, …, 99`. -/
instance : Centered World (Fin 100) := ⟨fun _ => .created⟩

def prior : WorldPrior World := uniformPrior World

def awake : Evidence (Fin 100) := fun _ => True

def inRoom53 : Evidence (Fin 100) := fun r => r = 53

lemma observerCount_eq (w : World) : observerCount (Fin 100) w = 100 := by
  unfold observerCount
  cases w
  simp [Centered.worldOf]

theorem fixed_selfLocating : SelfLocating prior awake inRoom53 :=
  ⟨53, 0, rfl, by norm_num [prior, uniformPrior], trivial, trivial, rfl, by simp [inRoom53]⟩

/-- **Fixed creation:** "the probability that I am in room 53 has no value". -/
theorem fixed_no_value : pbrCredence prior awake inRoom53 = none := by
  rw [pbrCredence, if_pos fixed_selfLocating]

/-- SSA treats me as a random sample anyway and says `1/100`. -/
theorem fixed_ssa : centeredPosterior prior ssaSelector awake inRoom53 = 1 / 100 := by
  simp [centeredPosterior, evidenceMass, postWeight, jointWeight_ssa, observerCount_eq, awake,
    inRoom53, prior, uniformPrior]

/-- Random assignment: the world records which room *I* was assigned to. -/
abbrev AssignedRoom := Fin 100

def assignedPrior : WorldPrior AssignedRoom := uniformPrior AssignedRoom

def awakeMe : Evidence (Me AssignedRoom) := fun _ => True

def myRoom53 : Evidence (Me AssignedRoom) := fun m => m.world = 53

/-- **Random assignment:** "it has the probability of 1% for the latter case". -/
theorem assigned_credence : pbrCredence assignedPrior awakeMe myRoom53 = some (1 / 100) := by
  rw [pbrCredence, if_neg (not_selfLocating_of_firstPerson (firstPerson_me AssignedRoom))]
  simp [worldEvidenceMass, worldPostWeight, worldLift, worldContent, assignedPrior,
    uniformPrior, awakeMe, myRoom53]

end Incubator

end
end Anthropics
