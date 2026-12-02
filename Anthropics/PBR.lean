import Anthropics.SleepingBeauty
import Anthropics.PPA

open Classical
open BigOperators

namespace Anthropics
noncomputable section

/-!
# Perspective-Based Reasoning (PBR)

Formalization of dadadarren, *"The First-Person Perspective Is Not A Random Sample"*
(LessWrong, 2022).

SSA, SIA and FNC all treat the first person as a random sample from some reference class
(an *observation selection effect*). They differ only in the sampling process. In this
project that sampling process is the `Selector`. PBR rejects it: "I am this person" is a
primitive fact with no explanation, so there is no sampling and no selector.

Consequences, as formalized here:

- **Self-locating propositions have no probability.** If two live centered states of the
  same world, both consistent with my evidence, disagree on `A`, then `A` asks *which of
  them I am*. `pbrCredence` returns `none`. The justification is
  `selfLocating_selector_arbitrary`: for such `A`, a selector can make the centered posterior
  *any* value in `[0, 1]`, so a number is pure convention.
- **Everything else is updated at the world level.** First-person evidence tells me that
  *I* exist with this evidence, which is a 0/1 fact about each world (`worldContent`). How
  many others share the evidence does not matter. This reuses the selector-free
  `worldPosteriorOnly` (`pbrCredence_world`).
- **Probabilities about a real process are fine.** If the first person is a fixed index and
  the uncertainty is about a process acting on it (the hat assignment), the model has one
  centered state per world (`FirstPerson`). Then nothing is self-locating and every
  selector theory agrees (`pbr_eq_sia`, `sia_eq_ssa_of_firstPerson`). There is no
  reference class: the other people need not even be in the model.

Modeling caveat: `worldContent` conditions on "*I* exist with evidence `E` in `w`". If the
first person's experiences come from a random process, that process should be modeled as
acting on the first person (a `FirstPerson` model). Otherwise, conditioning on "*someone*
in `w` has this experience" is FNC, which the post explicitly rejects as also assuming
self-sampling.
-/

section PBR

variable {W P : Type} [Centered W P] [Fintype W] [Fintype P]

/--
What first-person evidence says about the world: *I* exist in `w` with this evidence.
A 0/1 fact per world. The number of other states sharing the evidence does not count.
-/
def worldContent (E : Evidence P) : WorldEvidence W :=
  fun w => ∃ p, Centered.worldOf p = w ∧ E p

/-- World-level content of "my evidence is `E` and `A` holds of me". -/
def worldLift (E A : Evidence P) : WorldEvidence W :=
  fun w => ∃ p, Centered.worldOf p = w ∧ E p ∧ A p

/--
`A` is *self-locating* given `E`: within one live world, two states that I cannot tell apart
by my evidence disagree on `A`. So `A` asks which of them I am.
-/
def SelfLocating (π : WorldPrior W) (E A : Evidence P) : Prop :=
  ∃ p q : P, Centered.worldOf (W := W) p = Centered.worldOf q ∧
    0 < π.weight (Centered.worldOf p) ∧ E p ∧ E q ∧ A p ∧ ¬ A q

/--
The PBR credence in a centered proposition `A` given first-person evidence `E`:
- `none` if `A` is self-locating ("there is no way to assign any probability");
- otherwise selector-free world-level conditioning on `worldContent E`.
-/
def pbrCredence (π : WorldPrior W) (E A : Evidence P) : Option ℝ :=
  if SelfLocating π E A then none
  else some (worldEvidenceMass π (worldLift E A) / worldEvidenceMass π (worldContent E))

/-!
### Why self-locating probabilities have no value
-/

/-- The selector that puts weight `t` on `p`, `1 - t` on `q`, and nothing elsewhere. -/
def pairSelector (p q : P) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Selector W P where
  locWeight w r :=
    if Centered.worldOf r = w then (if r = p then t else if r = q then 1 - t else 0) else 0
  nonneg := by
    intro w r
    split_ifs <;> linarith
  supports_center := by
    intro w r h
    simp [h]

/--
**Self-locating credence is pure convention.** If `A` is self-locating given `E`, then for
every `t ∈ [0, 1]` some selector makes the centered posterior of `A` equal to `t`. SSA, SIA
and FNC each pick one of these values by positing a sampling process that is not there.
-/
theorem selfLocating_selector_arbitrary {π : WorldPrior W} {E A : Evidence P}
    (h : SelfLocating π E A) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ σ : Selector W P, centeredPosterior π σ E A = t := by
  obtain ⟨p, q, hw, hpos, hEp, hEq, hAp, hAq⟩ := h
  have hpq : p ≠ q := by
    rintro rfl
    exact hAq hAp
  refine ⟨pairSelector (W := W) p q t ht0 ht1, ?_⟩
  set σ := pairSelector (W := W) p q t ht0 ht1
  have hjw : ∀ r, jointWeight π σ r
      = π.weight (Centered.worldOf r) * (if r = p then t else if r = q then 1 - t else 0) := by
    intro r
    simp [σ, jointWeight, pairSelector]
  have hzero : ∀ r, r ≠ p ∧ r ≠ q → jointWeight π σ r = 0 := by
    intro r hr
    simp [hjw, hr.1, hr.2]
  have hZ : evidenceMass π σ E = π.weight (Centered.worldOf p) := by
    unfold evidenceMass
    rw [Fintype.sum_eq_add p q hpq (fun r hr => by simp [postWeight, hzero r hr]),
      show postWeight π σ E p = π.weight (Centered.worldOf p) * t by simp [postWeight, hEp, hjw],
      show postWeight π σ E q = π.weight (Centered.worldOf p) * (1 - t) by
        simp [postWeight, hEq, hjw, hpq.symm, hw]]
    ring
  have hN : (∑ r, if A r then postWeight π σ E r else 0)
      = π.weight (Centered.worldOf p) * t := by
    rw [Fintype.sum_eq_add p q hpq (fun r hr => by simp [postWeight, hzero r hr])]
    simp [postWeight, hEp, hAp, hAq, hjw]
  rw [centeredPosterior, hZ, hN, dif_neg (ne_of_gt hpos), mul_div_cancel_left₀ t (ne_of_gt hpos)]

/-!
### World-level propositions
-/

omit [Fintype P] in
/-- A proposition that only depends on the world is never self-locating. -/
theorem not_selfLocating_of_worldLevel {π : WorldPrior W} {E A : Evidence P}
    (B : W → Prop) (hA : ∀ p, A p ↔ B (Centered.worldOf p)) :
    ¬ SelfLocating π E A := by
  rintro ⟨p, q, hw, -, -, -, hAp, hAq⟩
  have hB : B (Centered.worldOf p) := (hA p).1 hAp
  rw [hw] at hB
  exact hAq ((hA q).2 hB)

omit [Fintype P] in
/-- The PBR credence in a world is the selector-free `worldPosteriorOnly` on `worldContent`. -/
theorem pbrCredence_world (π : WorldPrior W) (E : Evidence P) (w : W) :
    pbrCredence π E (fun p => Centered.worldOf p = w)
      = some (worldPosteriorOnly π (worldContent E) w) := by
  rw [pbrCredence, if_neg (not_selfLocating_of_worldLevel (fun v => v = w) (fun _ => Iff.rfl))]
  have hN : worldEvidenceMass π (worldLift E (fun p => Centered.worldOf p = w))
      = worldPostWeight π (worldContent E) w := by
    unfold worldEvidenceMass
    rw [Finset.sum_eq_single w]
    · unfold worldPostWeight
      congr 1
      exact propext ⟨fun ⟨p, hp, hE, _⟩ => ⟨p, hp, hE⟩, fun ⟨p, hp, hE⟩ => ⟨p, hp, hE, hp⟩⟩
    · intro v _ hv
      unfold worldPostWeight
      rw [if_neg]
      rintro ⟨p, hp, -, hpw⟩
      exact hv (hp.symm.trans hpw)
    · simp
  rw [hN, worldPosteriorOnly]
  split_ifs with hZ <;> simp [hZ]

/-!
### First-person models: uncertainty about a process, not about who I am
-/

variable (W P) in
/--
A *first-person model*: each world contains at most one centered state, namely me. The first
person is a fixed index, and worlds differ in what happens to them.
-/
def FirstPerson : Prop := Function.Injective (Centered.worldOf : P → W)

omit [Fintype P] in
/-- In a first-person model nothing is self-locating. -/
theorem not_selfLocating_of_firstPerson (hinj : FirstPerson W P) {π : WorldPrior W}
    {E A : Evidence P} : ¬ SelfLocating π E A := by
  rintro ⟨p, q, hw, -, -, -, hAp, hAq⟩
  exact hAq (hinj hw ▸ hAp)

lemma sum_eq_worldEvidenceMass_of_firstPerson (hinj : FirstPerson W P) (π : WorldPrior W)
    (B : P → Prop) :
    (∑ p, if B p then π.weight (Centered.worldOf p) else 0)
      = worldEvidenceMass π (fun w => ∃ p, Centered.worldOf p = w ∧ B p) := by
  unfold worldEvidenceMass worldPostWeight
  rw [← Finset.sum_fiberwise Finset.univ (Centered.worldOf (W := W))
    (fun p => if B p then π.weight (Centered.worldOf p) else 0)]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  by_cases hex : ∃ p, Centered.worldOf p = w ∧ B p
  · obtain ⟨p0, hp0, hB⟩ := hex
    rw [if_pos ⟨p0, hp0, hB⟩, Finset.sum_eq_single p0]
    · simp [hB, hp0]
    · intro b hb hne
      exact absurd (hinj ((Finset.mem_filter.mp hb).2.trans hp0.symm)) hne
    · intro h
      exact absurd (by simp [hp0]) h
  · rw [if_neg hex]
    refine Finset.sum_eq_zero (fun p hp => ?_)
    rw [if_neg]
    exact fun hB => hex ⟨p, (Finset.mem_filter.mp hp).2, hB⟩

/-- In a first-person model, PBR agrees with SIA. -/
theorem pbr_eq_sia (hinj : FirstPerson W P) (π : WorldPrior W) (E A : Evidence P) :
    pbrCredence π E A = some (centeredPosterior π siaSelector E A) := by
  rw [pbrCredence, if_neg (not_selfLocating_of_firstPerson hinj)]
  have hN : (∑ p, if A p then postWeight π siaSelector E p else 0)
      = worldEvidenceMass π (worldLift E A) := by
    have h := sum_eq_worldEvidenceMass_of_firstPerson hinj π (fun p => E p ∧ A p)
    refine Eq.trans (Finset.sum_congr rfl (fun p _ => ?_)) h
    by_cases hE : E p <;> by_cases hA : A p <;> simp [postWeight, jointWeight_sia, hE, hA]
  have hZ : evidenceMass π siaSelector E = worldEvidenceMass π (worldContent E) := by
    have h := sum_eq_worldEvidenceMass_of_firstPerson hinj π E
    refine Eq.trans (Finset.sum_congr rfl (fun p _ => ?_)) h
    by_cases hE : E p <;> simp [postWeight, jointWeight_sia, hE]
  rw [centeredPosterior, hN, hZ]
  split_ifs with h0 <;> simp [h0]

omit [Fintype W] in
lemma observerCount_eq_one_of_firstPerson (hinj : FirstPerson W P) (p : P) :
    observerCount P (Centered.worldOf (W := W) p) = 1 := by
  unfold observerCount
  rw [Finset.card_eq_one]
  exact ⟨p, by ext r; simp [hinj.eq_iff]⟩

/-- In a first-person model, SIA and SSA agree: there is no reference class to dispute. -/
theorem sia_eq_ssa_of_firstPerson (hinj : FirstPerson W P) (π : WorldPrior W)
    (E A : Evidence P) :
    centeredPosterior π siaSelector E A = centeredPosterior π ssaSelector E A :=
  centeredPosterior_eq_of_jointWeight_scale π 1 one_ne_zero
    (fun p => by
      rw [one_mul, jointWeight_ssa, jointWeight_sia, observerCount_eq_one_of_firstPerson hinj]
      simp) E A

end PBR

/-!
## The canonical first-person model
-/

/-- "Me, in world `w`": the first person as a primitive index across worlds. -/
structure Me (W : Type) where
  world : W
deriving DecidableEq

instance {W : Type} : Centered W (Me W) := ⟨Me.world⟩

instance {W : Type} [Fintype W] : Fintype (Me W) :=
  Fintype.ofEquiv W ⟨Me.mk, Me.world, fun _ => rfl, fun _ => rfl⟩

theorem firstPerson_me (W : Type) : FirstPerson W (Me W) :=
  fun ⟨_⟩ ⟨_⟩ h => congrArg Me.mk h

@[simp] lemma exists_me {W : Type} (w : W) (B : Me W → Prop) :
    (∃ p : Me W, Centered.worldOf p = w ∧ B p) ↔ B ⟨w⟩ :=
  ⟨fun ⟨⟨_⟩, hw, hB⟩ => hw ▸ hB, fun hB => ⟨⟨w⟩, rfl, hB⟩⟩

@[simp] lemma exists_me_world {W : Type} (w : W) :
    (∃ p : Me W, Centered.worldOf p = w) ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨⟨w⟩, rfl⟩⟩

/-- The uniform (unnormalized) prior. -/
def uniformPrior (W : Type) [Fintype W] [Nonempty W] : WorldPrior W where
  weight _ := 1
  nonneg _ := zero_le_one
  nonzero_total := Finset.sum_pos (fun _ _ => one_pos) Finset.univ_nonempty

end
end Anthropics
