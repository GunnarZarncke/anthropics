import Anthropics.Core

open Classical
open BigOperators

namespace Anthropics
noncomputable section

/-!
# The Parametric Process Assumption (PPA)

Formalization of the PPA from Onid, *"The PPA: A New Approach to Anthropics"*
(LessWrong, 2026).

The PPA splits the uncertainty about which world is actual into two layers:

- **parameters** `θ`: fixed but unknown facts (the googolth digit of pi, the size of
  the universe, its "propensity for life"). These are treated *SSA-ishly*.
- **process** `u`: genuinely random dynamics given the parameters (coin flips, how
  long a species survives). These are treated *SIA-ishly*.

In this framework a world `w : W` is a full `(θ, u)` pair, and the parameter split is
just a map `param : W → Θ`. The (full) PPA distribution over centered states is

  `P^PPA(w, o) ∝ P(w) / E[n_W | θ = param w, n_W > 0]`   for `o` an observer in `w`,

i.e. the SIA weight `P(w)` divided by the expected number of observers at the given
parameter setting (counting only worlds that contain observers at all).

Since the PPA is again a per-world, per-perspective weighting, it fits the existing
`Selector` interface. Unlike the SIA and SSA selectors, the PPA selector depends on the
world prior (through the expectation) and on the chosen parameter split.

Main results:
- `ppa_param_mass`: the PPA's marginal on parameters is the prior restricted to
  parameter values that can produce observers, as under the SSA (no presumptuousness);
- `ppa_worldPosterior_eq_sia`: if nothing is a parameter (`Θ` a subsingleton), the PPA
  is the SIA;
- `ppa_worldPosterior_eq_ssa`: if everything is a parameter (`param` injective), the
  PPA is the SSA.
-/

section Counting

variable {W P : Type} [Centered W P] [Fintype P]

/-- Number of observers (centered states) in world `w`. -/
def observerCount (P : Type) [Centered W P] [Fintype P] (w : W) : ℕ :=
  (Finset.univ.filter (fun p : P => Centered.worldOf p = w)).card

lemma observerCount_worldOf_pos (p : P) :
    0 < observerCount P (Centered.worldOf (W := W) p) :=
  Finset.card_pos.mpr ⟨p, by simp⟩

/--
Summing a world-level quantity over the perspectives of a set of worlds counts each
world once per observer.
-/
lemma sum_perspectives_of_worlds (s : Finset W) (f : W → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : P => Centered.worldOf p ∈ s), f (Centered.worldOf p)
      = ∑ w ∈ s, (observerCount P w : ℝ) * f w := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Centered.worldOf) (t := s)
    (fun p hp => (Finset.mem_filter.mp hp).2)]
  refine Finset.sum_congr rfl (fun w hw => ?_)
  have hfib : (Finset.univ.filter (fun p : P => Centered.worldOf p ∈ s)).filter
      (fun p => Centered.worldOf p = w)
        = Finset.univ.filter (fun p : P => Centered.worldOf p = w) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hw, h⟩
  rw [hfib, Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),
    Finset.sum_const, nsmul_eq_mul, observerCount]

end Counting

/-!
## SIA and SSA as selectors

Generic versions of the Sleeping Beauty `thirderSelector` and `halferSelector`.
-/

section Classical

variable {W P : Type} [Centered W P] [Fintype W] [Fintype P]

/-- SIA: `P(w, o) ∝ P(w)`. Every observer gets the full weight of its world. -/
def siaSelector : Selector W P where
  locWeight w p := if Centered.worldOf p = w then 1 else 0
  nonneg := by
    intro w p
    split_ifs <;> norm_num
  supports_center := by
    intro w p h
    simp [h]

/-- SSA: `P(w, o) ∝ P(w) / n_w`. The world's mass is split among its observers. -/
def ssaSelector : Selector W P where
  locWeight w p := if Centered.worldOf p = w then ((observerCount P w : ℝ))⁻¹ else 0
  nonneg := by
    intro w p
    split_ifs <;> positivity
  supports_center := by
    intro w p h
    simp [h]

end Classical

/-!
## The PPA selector
-/

section PPA

variable {W P Θ : Type} [Centered W P] [Fintype W] [Fintype P]

/-- Worlds with parameter `θ` that contain at least one observer. -/
def liveWorlds (P : Type) [Centered W P] [Fintype P]
    (param : W → Θ) (θ : Θ) : Finset W :=
  Finset.univ.filter (fun w => param w = θ ∧ 0 < observerCount P w)

/-- Unnormalized `P(θ, n > 0)`. -/
def liveParamMass (P : Type) [Centered W P] [Fintype P]
    (π : WorldPrior W) (param : W → Θ) (θ : Θ) : ℝ :=
  ∑ w ∈ liveWorlds P param θ, π.weight w

/-- Unnormalized `E[n ; θ, n > 0]`. -/
def liveObserverMass (P : Type) [Centered W P] [Fintype P]
    (π : WorldPrior W) (param : W → Θ) (θ : Θ) : ℝ :=
  ∑ w ∈ liveWorlds P param θ, π.weight w * observerCount P w

/--
`E[n_W | θ, n_W > 0]`: the expected number of observers at parameter setting `θ`,
conditioned on there being any. This is the PPA's "propensity" denominator.
-/
def expectedObservers (P : Type) [Centered W P] [Fintype P]
    (π : WorldPrior W) (param : W → Θ) (θ : Θ) : ℝ :=
  liveObserverMass P π param θ / liveParamMass P π param θ

lemma liveParamMass_nonneg (π : WorldPrior W) (param : W → Θ) (θ : Θ) :
    0 ≤ liveParamMass P π param θ :=
  Finset.sum_nonneg (fun w _ => π.nonneg w)

lemma liveObserverMass_nonneg (π : WorldPrior W) (param : W → Θ) (θ : Θ) :
    0 ≤ liveObserverMass P π param θ :=
  Finset.sum_nonneg (fun w _ => mul_nonneg (π.nonneg w) (by positivity))

lemma expectedObservers_nonneg (π : WorldPrior W) (param : W → Θ) (θ : Θ) :
    0 ≤ expectedObservers P π param θ :=
  div_nonneg (liveObserverMass_nonneg π param θ) (liveParamMass_nonneg π param θ)

/--
PPA: `P(w, o) ∝ P(w) / E[n | param w, n > 0]`.

SIA within a parameter setting (the process), SSA across parameter settings.
-/
def ppaSelector (π : WorldPrior W) (param : W → Θ) : Selector W P where
  locWeight w p :=
    if Centered.worldOf p = w then (expectedObservers P π param (param w))⁻¹ else 0
  nonneg := by
    intro w p
    split_ifs
    · exact inv_nonneg.mpr (expectedObservers_nonneg π param _)
    · exact le_refl 0
  supports_center := by
    intro w p h
    simp [h]

/--
Principle of indifference: once world (and hence parameters) are fixed, the PPA is
uniform over the observers in that world.
-/
lemma ppa_uniform_within_world (π : WorldPrior W) (param : W → Θ) (w : W) (p q : P)
    (hp : Centered.worldOf p = w) (hq : Centered.worldOf q = w) :
    (ppaSelector π param).locWeight w p = (ppaSelector π param).locWeight w q := by
  simp [ppaSelector, hp, hq]

lemma jointWeight_ppa (π : WorldPrior W) (param : W → Θ) (p : P) :
    jointWeight π (ppaSelector π param) p
      = π.weight (Centered.worldOf p)
          * (expectedObservers P π param (param (Centered.worldOf p)))⁻¹ := by
  simp [jointWeight, ppaSelector]

omit [Fintype P] in
lemma jointWeight_sia (π : WorldPrior W) (p : P) :
    jointWeight π (siaSelector (W := W)) p = π.weight (Centered.worldOf p) := by
  simp [jointWeight, siaSelector]

lemma jointWeight_ssa (π : WorldPrior W) (p : P) :
    jointWeight π (ssaSelector (W := W)) p
      = π.weight (Centered.worldOf p) * ((observerCount P (Centered.worldOf (W := W) p) : ℝ))⁻¹ := by
  simp [jointWeight, ssaSelector]

/--
**No presumptuousness.** Under the PPA the total centered mass carried by a parameter
value `θ` is `P(θ, n > 0)`: the prior, restricted to parameter settings that can produce
observers. Parameters that tend to produce *more* observers get no extra weight.
-/
theorem ppa_param_mass (π : WorldPrior W) (param : W → Θ) (θ : Θ) :
    ∑ p ∈ Finset.univ.filter (fun p : P => param (Centered.worldOf p) = θ),
        jointWeight π (ppaSelector π param) p
      = liveParamMass P π param θ := by
  set M := liveParamMass P π param θ
  set N := liveObserverMass P π param θ
  -- every world reached by a perspective is live, so we may restrict to `liveWorlds`
  have hfilter : Finset.univ.filter (fun p : P => param (Centered.worldOf p) = θ)
      = Finset.univ.filter (fun p : P => Centered.worldOf p ∈ liveWorlds P param θ) := by
    ext p
    simp [liveWorlds, observerCount_worldOf_pos p]
  have hsum : ∑ p ∈ Finset.univ.filter (fun p : P => param (Centered.worldOf p) = θ),
        jointWeight π (ppaSelector π param) p = N * (N / M)⁻¹ := by
    rw [hfilter]
    simp_rw [jointWeight_ppa]
    rw [Finset.sum_congr rfl (g := fun p => π.weight (Centered.worldOf p) * (N / M)⁻¹)
        (fun p hp => by
          have := (Finset.mem_filter.mp hp).2
          simp only [liveWorlds, Finset.mem_filter] at this
          rw [this.2.1]; rfl),
      sum_perspectives_of_worlds (P := P) (liveWorlds P param θ)
        (fun w => π.weight w * (N / M)⁻¹)]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl (fun w _ => mul_comm _ _)
  rw [hsum]
  by_cases hN : N = 0
  · -- no live observer mass: then the live prior mass vanishes too
    have hM : M = 0 := by
      have hterms := (Finset.sum_eq_zero_iff_of_nonneg
        (fun w _ => mul_nonneg (π.nonneg w) (by positivity))).mp hN
      refine Finset.sum_eq_zero (fun w hw => ?_)
      have hpos : (0 : ℝ) < observerCount P w := by
        exact_mod_cast (Finset.mem_filter.mp hw).2.2
      rcases mul_eq_zero.mp (hterms w hw) with h | h
      · exact h
      · exact absurd h hpos.ne'
    simp [hN, hM]
  · by_cases hM : M = 0
    · simp [hM]
    · field_simp

/-!
## Posterior invariance under rescaling
-/

section Rescaling

variable {σ σ' : Selector W P}

lemma worldPosterior_eq_of_jointWeight_scale (π : WorldPrior W) (c : ℝ) (hc : c ≠ 0)
    (h : ∀ p, jointWeight π σ' p = c * jointWeight π σ p) (E : Evidence P) (w : W) :
    worldPosterior π σ' E w = worldPosterior π σ E w := by
  have hpost : ∀ p, postWeight π σ' E p = c * postWeight π σ E p := by
    intro p; by_cases hE : E p <;> simp [postWeight, hE, h p]
  have hZ : evidenceMass π σ' E = c * evidenceMass π σ E := by
    simp [evidenceMass, hpost, Finset.mul_sum]
  have hN : worldMassNumerator π σ' E w = c * worldMassNumerator π σ E w := by
    simp [worldMassNumerator, hpost, Finset.mul_sum]
  unfold worldPosterior worldPosteriorNZ
  by_cases h0 : evidenceMass π σ E = 0
  · simp [hZ, h0]
  · simp only [hZ, hN]
    rw [dif_neg (mul_ne_zero hc h0), dif_neg h0]
    exact mul_div_mul_left _ _ hc

lemma centeredPosterior_eq_of_jointWeight_scale (π : WorldPrior W) (c : ℝ) (hc : c ≠ 0)
    (h : ∀ p, jointWeight π σ' p = c * jointWeight π σ p) (E A : Evidence P) :
    centeredPosterior π σ' E A = centeredPosterior π σ E A := by
  have hpost : ∀ p, postWeight π σ' E p = c * postWeight π σ E p := by
    intro p; by_cases hE : E p <;> simp [postWeight, hE, h p]
  have hZ : evidenceMass π σ' E = c * evidenceMass π σ E := by
    simp [evidenceMass, hpost, Finset.mul_sum]
  have hN : (∑ p, if A p then postWeight π σ' E p else 0)
      = c * ∑ p, if A p then postWeight π σ E p else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _ => by split_ifs <;> simp [hpost])
  unfold centeredPosterior
  by_cases h0 : evidenceMass π σ E = 0
  · simp [hZ, h0]
  · simp only [hZ, hN]
    rw [dif_neg (mul_ne_zero hc h0), dif_neg h0]
    exact mul_div_mul_left _ _ hc

end Rescaling

/-!
## The two extremes: all-process is SIA, all-parameter is SSA
-/

/--
If nothing is a parameter (all uncertainty is process), PPA weights are a constant
multiple of SIA weights.
-/
lemma ppa_jointWeight_scale_sia [Subsingleton Θ] (π : WorldPrior W) (param : W → Θ) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ p : P,
      jointWeight π (ppaSelector π param) p = c * jointWeight π (siaSelector (W := W)) p := by
  by_cases hlive : ∃ w, 0 < π.weight w ∧ 0 < observerCount P w
  · obtain ⟨w₀, hπ, hn⟩ := hlive
    set θ := param w₀
    have hall : ∀ w, param w = θ := fun w => Subsingleton.elim _ _
    have hmem : w₀ ∈ liveWorlds P param θ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hn⟩
    have hM : 0 < liveParamMass P π param θ :=
      lt_of_lt_of_le hπ (Finset.single_le_sum (fun w _ => π.nonneg w) hmem)
    have hN : 0 < liveObserverMass P π param θ :=
      lt_of_lt_of_le (mul_pos hπ (by exact_mod_cast hn))
        (Finset.single_le_sum (f := fun w => π.weight w * (observerCount P w : ℝ))
          (fun w _ => mul_nonneg (π.nonneg w) (by positivity)) hmem)
    refine ⟨(expectedObservers P π param θ)⁻¹,
      inv_ne_zero (div_pos hN hM).ne', fun p => ?_⟩
    rw [jointWeight_ppa, jointWeight_sia, hall, mul_comm]
  · -- no observer has prior mass: all centered weights vanish under both selectors
    refine ⟨1, one_ne_zero, fun p => ?_⟩
    have h0 : π.weight (Centered.worldOf p) = 0 := by
      by_contra hne
      exact hlive ⟨_, lt_of_le_of_ne (π.nonneg _) (Ne.symm hne), observerCount_worldOf_pos p⟩
    rw [jointWeight_ppa, jointWeight_sia, h0]
    simp

/-- **All process ⇒ SIA.** -/
theorem ppa_worldPosterior_eq_sia [Subsingleton Θ] (π : WorldPrior W) (param : W → Θ)
    (E : Evidence P) (w : W) :
    worldPosterior π (ppaSelector π param) E w = worldPosterior π siaSelector E w := by
  obtain ⟨c, hc, h⟩ := ppa_jointWeight_scale_sia (P := P) π param
  exact worldPosterior_eq_of_jointWeight_scale π c hc h E w

theorem ppa_centeredPosterior_eq_sia [Subsingleton Θ] (π : WorldPrior W) (param : W → Θ)
    (E A : Evidence P) :
    centeredPosterior π (ppaSelector π param) E A = centeredPosterior π siaSelector E A := by
  obtain ⟨c, hc, h⟩ := ppa_jointWeight_scale_sia (P := P) π param
  exact centeredPosterior_eq_of_jointWeight_scale π c hc h E A

/--
If everything is a parameter (`param` distinguishes all worlds), the PPA weights
coincide with the SSA weights.
-/
lemma ppa_jointWeight_eq_ssa (π : WorldPrior W) (param : W → Θ)
    (hinj : Function.Injective param) (p : P) :
    jointWeight π (ppaSelector π param) p = jointWeight π (ssaSelector (W := W)) p := by
  have hn : 0 < observerCount P (Centered.worldOf (W := W) p) := observerCount_worldOf_pos p
  rw [jointWeight_ppa, jointWeight_ssa]
  generalize Centered.worldOf (W := W) p = w at hn ⊢
  have hlive : liveWorlds P param (param w) = {w} := by
    ext v
    simp only [liveWorlds, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · exact fun h => hinj h.1
    · rintro rfl; exact ⟨rfl, hn⟩
  by_cases hπ : π.weight w = 0
  · simp [hπ]
  · congr 1
    simp only [expectedObservers, liveObserverMass, liveParamMass, hlive,
      Finset.sum_singleton]
    rw [mul_div_cancel_left₀ _ hπ]

/-- **All parameter ⇒ SSA.** -/
theorem ppa_worldPosterior_eq_ssa (π : WorldPrior W) (param : W → Θ)
    (hinj : Function.Injective param) (E : Evidence P) (w : W) :
    worldPosterior π (ppaSelector π param) E w = worldPosterior π ssaSelector E w :=
  worldPosterior_eq_of_jointWeight_scale π 1 one_ne_zero
    (fun p => by rw [one_mul, ppa_jointWeight_eq_ssa π param hinj]) E w

theorem ppa_centeredPosterior_eq_ssa (π : WorldPrior W) (param : W → Θ)
    (hinj : Function.Injective param) (E A : Evidence P) :
    centeredPosterior π (ppaSelector π param) E A = centeredPosterior π ssaSelector E A :=
  centeredPosterior_eq_of_jointWeight_scale π 1 one_ne_zero
    (fun p => by rw [one_mul, ppa_jointWeight_eq_ssa π param hinj]) E A

end PPA

end
end Anthropics
