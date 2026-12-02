import Anthropics.Core

open Classical
open BigOperators

namespace Anthropics
noncomputable section

/-!
# The Stream of Observations Assumption (SOA)

Formalization of Stuart Armstrong, *"Stream of Observations Assumption (SOA): a consistent
anthropic probability theory that seems to avoid the paradoxes"* (LessWrong, 2026).

SSA, SIA and the PPA all start from a prior over *worlds* and then add a rule
(a `Selector`) for spreading world mass over centered states. The SOA instead puts the
prior on the agent's **stream of observations** `h`:

- the fundamental prior is the universal prior `P_L(h) = ∑_{q → h} 2^{-|q|}`, summing over
  programs `q` of a prefix-free language `L` whose output begins with `h`;
- predictions are the normalized conditionals `P_L(h' | h) = P_L(h') / P_L(h)` for `h ≤ h'`;
- a *world model* `φ` (internal variables `V_i` with a prior) is just another
  distribution `P_φ` over histories, and a history `h` *validates* `φ` when
  `P_L(h' | h) = (1 - ε) P_φ(h' | h) + ε e(h' | h)` for all `h' ≥ h`;
- the agent's credences are those of the validated model, conditioned on `h`.

## Modeling choices

Both `P_L` and `P_φ` have the same shape: a weighted family of *generators* (programs,
or joint assignments of the model's internal variables), each producing a stream. That
shape is `StreamSource`. Streams are finite lists. A generator whose stream stops
models death (or non-existence): this is why `P_L` is only a *semimeasure*, and
`mass_eq_sum_extend_add_stop` makes the defect exact.

What is **not** formalized, because the post itself leaves it informal or it is
uncomputable:
- the actual universal prior over all programs: `universalPrior` takes any finite family
  of programs with lengths and outputs;
- which models a given `L` validates: validation is a hypothesis, not computed;
- "low Kolmogorov complexity in `L`" (post-anthropic condition 4) and "reasonable
  language": these are an abstract predicate `Simple`.

## Main results

- `credence_eq_expected_next`, `credence_martingale`: SOA credences satisfy conservation
  of expected evidence, with death as an explicit branch. This is the sense in which the SOA
  is "consistent" (unlike FNC or SIA under duplication).
- `Validates.abs_sub_le`: validated models predict within `ε` of `P_L`.
- `validates_iff_of_agree_on_consistent`, `credence_eq_of_agree_on_consistent`: models
  that differ only on counterfactual generators (inconsistent with `h`) are validated
  together and give identical credences. *Validation does not validate priors.*
- `cond_scale`, `cond_replicate`, `validates_replicate_iff`: single universe, multiverse
  and copied-parallel worlds make identical predictions, so the SOA cannot tell them apart,
  although their SIA masses differ by the number of copies (`mass_replicate`).
- `centeredSource_credence`, `centeredSource_credence_world`: a centered model
  `(WorldPrior, Selector, Model)` is a stream source, and its SOA credences are the
  existing `centeredPosterior` and `worldPosterior`.
- `centeredSource_derived`, `derivedSelector_unique`: conversely, every world model over
  centered states *is* such a centered model, with a selector derived from it (each
  agent's share of its world's weight), unique on worlds of positive weight.
- `validates_iff_of_stopMass_eq`: validation sees only the stream marginal, so models that
  differ behind it (e.g. in how a world's mass is split among agents with identical
  streams) are validated together. `credence_stream_eq_of_validates_zero`: what exact
  validation does fix is every proposition settled by the stream itself.

So the selector is derived **from the world model**, not from the observations: choosing
the model remains a modeling step, which the post guides by simplicity.
-/

/-- A history: the finite stream of observations so far. `h <+: h'` means `h'` extends `h`. -/
abbrev History (O : Type) := List O

/-!
## Stream sources
-/

/--
A weighted family of generators, each producing a stream of observations.

- For the universal prior, generators are programs `q` with weight `2^{-|q|}`.
- For a world model `φ`, generators are joint assignments of its internal variables
  (worlds, agent locations, coin flips...) with their prior weight.

Weights are unnormalized ("proportional to"), as in the post.
-/
structure StreamSource (G O : Type) where
  weight : G → ℝ
  nonneg : ∀ g, 0 ≤ weight g
  out : G → History O

namespace StreamSource

variable {G O : Type} [Fintype G] (S : StreamSource G O)

/-- Unnormalized `P(h)`: total weight of generators whose stream begins with `h`. -/
def mass (h : History O) : ℝ :=
  ∑ g, if h <+: S.out g then S.weight g else 0

/-- Normalized conditional `P(h' | h) = P(h') / P(h)` (meaningful for `h <+: h'`). -/
def cond (h h' : History O) : ℝ :=
  S.mass h' / S.mass h

/-- Keep only the generators satisfying `A` (setting an internal variable, `φ_{V = a}`). -/
def restrict (A : G → Prop) : StreamSource G O where
  weight g := if A g then S.weight g else 0
  nonneg g := by by_cases hA : A g <;> simp [hA, S.nonneg g]
  out := S.out

/-- Unnormalized `P(h, A)`. -/
def jointMass (h : History O) (A : G → Prop) : ℝ :=
  (S.restrict A).mass h

/--
The SOA credence in a proposition `A` about the model's internal variables, given the
history `h`: `P(A | h)`. Returns `0` if `h` has zero mass.
-/
def credence (h : History O) (A : G → Prop) : ℝ :=
  S.jointMass h A / S.mass h

/-- Mass of generators whose stream is exactly `h`: those that die right after `h`. -/
def stopMass (h : History O) : ℝ :=
  ∑ g, if S.out g = h then S.weight g else 0

/-- Unnormalized `P(stream stops at h, A)`. -/
def stopJointMass (h : History O) (A : G → Prop) : ℝ :=
  (S.restrict A).stopMass h

/-- Probability that the stream stops (death) right after `h`. -/
def stopProb (h : History O) : ℝ :=
  S.stopMass h / S.mass h

/-- Credence in `A` among the streams that stop right after `h`. -/
def stopCredence (h : History O) (A : G → Prop) : ℝ :=
  S.stopJointMass h A / S.stopMass h

lemma mass_nonneg (h : History O) : 0 ≤ S.mass h :=
  Finset.sum_nonneg (fun g _ => ite_nonneg (S.nonneg g) le_rfl)

lemma stopMass_nonneg (h : History O) : 0 ≤ S.stopMass h :=
  Finset.sum_nonneg (fun g _ => ite_nonneg (S.nonneg g) le_rfl)

lemma jointMass_nonneg (h : History O) (A : G → Prop) : 0 ≤ S.jointMass h A :=
  (S.restrict A).mass_nonneg h

lemma jointMass_le_mass (h : History O) (A : G → Prop) : S.jointMass h A ≤ S.mass h := by
  refine Finset.sum_le_sum (fun g _ => ?_)
  by_cases h1 : h <+: S.out g <;> by_cases h2 : A g <;>
    simp [restrict, h1, h2, S.nonneg g]

lemma stopJointMass_le_stopMass (h : History O) (A : G → Prop) :
    S.stopJointMass h A ≤ S.stopMass h := by
  refine Finset.sum_le_sum (fun g _ => ?_)
  by_cases h1 : S.out g = h <;> by_cases h2 : A g <;>
    simp [restrict, h1, h2, S.nonneg g]

/-- Longer histories have less mass. -/
lemma mass_antitone {h h' : History O} (hp : h <+: h') : S.mass h' ≤ S.mass h := by
  refine Finset.sum_le_sum (fun g _ => ?_)
  by_cases h1 : h' <+: S.out g
  · simp [h1, hp.trans h1]
  · simp only [h1, if_false]
    exact ite_nonneg (S.nonneg g) le_rfl

lemma cond_nonneg (h h' : History O) : 0 ≤ S.cond h h' :=
  div_nonneg (S.mass_nonneg h') (S.mass_nonneg h)

lemma cond_le_one {h h' : History O} (hp : h <+: h') : S.cond h h' ≤ 1 :=
  div_le_one_of_le₀ (S.mass_antitone hp) (S.mass_nonneg h)

lemma cond_self {h : History O} (hm : S.mass h ≠ 0) : S.cond h h = 1 :=
  div_self hm

/-- Chain rule: `P(h'' | h) = P(h' | h) · P(h'' | h')`. -/
lemma cond_mul_cond {h h' h'' : History O} (hm : S.mass h' ≠ 0) :
    S.cond h h' * S.cond h' h'' = S.cond h h'' := by
  unfold cond
  rw [div_mul_div_comm, mul_comm (S.mass h'), mul_div_mul_right _ _ hm]

/-!
### One step of the stream: next observation or death
-/

/-- A stream beginning with `h` either is `h`, or continues with exactly one next symbol. -/
private lemma ite_prefix_split [Fintype O] (h l : List O) (c : ℝ) :
    (if h <+: l then c else 0)
      = (∑ o, if h ++ [o] <+: l then c else 0) + (if l = h then c else 0) := by
  by_cases hp : h <+: l
  · obtain ⟨t, rfl⟩ := hp
    cases t with
    | nil =>
      have hno : ∀ o, ¬ (h ++ [o] <+: h) := by
        intro o ho
        have := ho.length_le
        simp at this
      rw [List.append_nil]
      simp [hno]
    | cons a t =>
      have hiff : ∀ o, (h ++ [o] <+: h ++ a :: t) ↔ o = a := by
        intro o
        rw [List.prefix_append_right_inj]
        simp [List.cons_prefix_cons]
      have hne : h ++ a :: t ≠ h := by
        intro he
        have := congrArg List.length he
        simp at this
      simp [hiff, hne]
  · have h1 : ∀ o, ¬ (h ++ [o] <+: l) :=
      fun o ho => hp ((List.prefix_append h [o]).trans ho)
    have h2 : l ≠ h := by
      rintro rfl
      exact hp (List.prefix_refl l)
    simp [hp, h1, h2]

/--
**Death is the semimeasure defect.** The mass of `h` splits into the masses of its
one-step extensions plus the mass of streams that stop at `h`.
-/
theorem mass_eq_sum_extend_add_stop [Fintype O] (h : History O) :
    S.mass h = ∑ o, S.mass (h ++ [o]) + S.stopMass h := by
  unfold mass stopMass
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun g _ => ite_prefix_split h (S.out g) (S.weight g))

/-- `P` is a semimeasure: `∑_o P(h o) ≤ P(h)`. -/
theorem sum_mass_extend_le [Fintype O] (h : History O) :
    ∑ o, S.mass (h ++ [o]) ≤ S.mass h := by
  rw [S.mass_eq_sum_extend_add_stop h]
  linarith [S.stopMass_nonneg h]

/-- Next-observation probabilities and the probability of death sum to one. -/
theorem sum_cond_extend_add_stopProb [Fintype O] {h : History O} (hm : S.mass h ≠ 0) :
    ∑ o, S.cond h (h ++ [o]) + S.stopProb h = 1 := by
  unfold cond stopProb
  rw [← Finset.sum_div, ← add_div, ← S.mass_eq_sum_extend_add_stop h, div_self hm]

lemma cond_mul_credence (h h' : History O) (A : G → Prop) :
    S.cond h h' * S.credence h' A = S.jointMass h' A / S.mass h := by
  unfold cond credence
  by_cases hm : S.mass h' = 0
  · have hj : S.jointMass h' A = 0 :=
      le_antisymm ((S.jointMass_le_mass h' A).trans hm.le) (S.jointMass_nonneg h' A)
    simp [hm, hj]
  · rw [div_mul_div_comm, mul_comm (S.mass h'), mul_div_mul_right _ _ hm]

lemma stopProb_mul_stopCredence (h : History O) (A : G → Prop) :
    S.stopProb h * S.stopCredence h A = S.stopJointMass h A / S.mass h := by
  unfold stopProb stopCredence
  by_cases hm : S.stopMass h = 0
  · have hj : S.stopJointMass h A = 0 :=
      le_antisymm ((S.stopJointMass_le_stopMass h A).trans hm.le)
        (Finset.sum_nonneg (fun g _ => ite_nonneg ((S.restrict A).nonneg g) le_rfl))
    simp [hm, hj]
  · rw [div_mul_div_comm, mul_comm (S.stopMass h), mul_div_mul_right _ _ hm]

/--
**Consistency (conservation of expected evidence).** The current SOA credence equals the
expected credence after the next observation, with death counted as its own outcome.
-/
theorem credence_eq_expected_next [Fintype O] (h : History O) (A : G → Prop) :
    S.credence h A
      = ∑ o, S.cond h (h ++ [o]) * S.credence (h ++ [o]) A
          + S.stopProb h * S.stopCredence h A := by
  simp_rw [S.cond_mul_credence, S.stopProb_mul_stopCredence]
  rw [← Finset.sum_div, ← add_div]
  show S.jointMass h A / S.mass h = _
  congr 1
  exact (S.restrict A).mass_eq_sum_extend_add_stop h

/-- **Martingale.** If no stream can end at `h`, credences cannot drift predictably. -/
theorem credence_martingale [Fintype O] (h : History O) (A : G → Prop)
    (hstop : S.stopMass h = 0) :
    S.credence h A = ∑ o, S.cond h (h ++ [o]) * S.credence (h ++ [o]) A := by
  rw [S.credence_eq_expected_next h A]
  simp [stopProb, hstop]

/-!
### Models that agree on everything consistent with `h`
-/

section Agree

variable (φ φ' : StreamSource G O)

/--
If `φ'` and `φ` have the same streams and proportional weights on every generator consistent
with `h`, their masses are proportional on all extensions of `h`.
-/
lemma mass_eq_mul_of_agree_on_consistent {h : History O} {c : ℝ} (hout : φ'.out = φ.out)
    (hw : ∀ g, h <+: φ.out g → φ'.weight g = c * φ.weight g)
    {h' : History O} (hp : h <+: h') :
    φ'.mass h' = c * φ.mass h' := by
  unfold mass
  rw [Finset.mul_sum, hout]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  by_cases h1 : h' <+: φ.out g
  · simp [h1, hw g (hp.trans h1)]
  · simp [h1]

/-- Same streams, proportional weights on consistent generators ⇒ same predictions. -/
theorem cond_eq_of_agree_on_consistent {h : History O} {c : ℝ} (hc : c ≠ 0)
    (hout : φ'.out = φ.out) (hw : ∀ g, h <+: φ.out g → φ'.weight g = c * φ.weight g)
    {h' : History O} (hp : h <+: h') :
    φ'.cond h h' = φ.cond h h' := by
  unfold cond
  rw [mass_eq_mul_of_agree_on_consistent φ φ' hout hw hp,
    mass_eq_mul_of_agree_on_consistent φ φ' hout hw (List.prefix_refl h),
    mul_div_mul_left _ _ hc]

/-- Same streams, proportional weights on consistent generators ⇒ same credences. -/
theorem credence_eq_of_agree_on_consistent {h : History O} {c : ℝ} (hc : c ≠ 0)
    (hout : φ'.out = φ.out) (hw : ∀ g, h <+: φ.out g → φ'.weight g = c * φ.weight g)
    (A : G → Prop) :
    φ'.credence h A = φ.credence h A := by
  have hwA : ∀ g, h <+: (φ.restrict A).out g →
      (φ'.restrict A).weight g = c * (φ.restrict A).weight g := by
    intro g hg
    by_cases hA : A g <;> simp [restrict, hA, hw g hg]
  unfold credence jointMass
  rw [mass_eq_mul_of_agree_on_consistent (φ.restrict A) (φ'.restrict A) hout hwA
      (List.prefix_refl h),
    mass_eq_mul_of_agree_on_consistent φ φ' hout hw (List.prefix_refl h),
    mul_div_mul_left _ _ hc]

end Agree

/-!
### Rescaling and replication: single universe, multiverse, copied-parallel worlds
-/

/-- Multiply every weight by `c` (e.g. multiverse `φ_M` vs. single universe `φ_I`). -/
def scale (c : ℝ) (hc : 0 ≤ c) : StreamSource G O where
  weight g := c * S.weight g
  nonneg g := mul_nonneg hc (S.nonneg g)
  out := S.out

/-- `k` exact copies of every generator (copied-parallel worlds `φ_C`). -/
def replicate (k : ℕ) : StreamSource (G × Fin k) O where
  weight x := S.weight x.1
  nonneg x := S.nonneg x.1
  out x := S.out x.1

lemma mass_scale (c : ℝ) (hc : 0 ≤ c) (h : History O) :
    (S.scale c hc).mass h = c * S.mass h :=
  mass_eq_mul_of_agree_on_consistent S (S.scale c hc) rfl (fun _ _ => rfl) (List.nil_prefix)

lemma cond_scale {c : ℝ} (hc : 0 ≤ c) (hc0 : c ≠ 0) (h h' : History O) :
    (S.scale c hc).cond h h' = S.cond h h' := by
  unfold cond
  rw [mass_scale, mass_scale, mul_div_mul_left _ _ hc0]

lemma credence_scale {c : ℝ} (hc : 0 ≤ c) (hc0 : c ≠ 0) (h : History O) (A : G → Prop) :
    (S.scale c hc).credence h A = S.credence h A :=
  credence_eq_of_agree_on_consistent S (S.scale c hc) hc0 rfl (fun _ _ => rfl) A

/-- Copying every stream `k` times multiplies the mass of each history by `k`. -/
lemma mass_replicate (k : ℕ) (h : History O) :
    (S.replicate k).mass h = k * S.mass h := by
  simp [mass, replicate, Fintype.sum_prod_type, Finset.mul_sum]

lemma cond_replicate {k : ℕ} (hk : k ≠ 0) (h h' : History O) :
    (S.replicate k).cond h h' = S.cond h h' := by
  unfold cond
  rw [mass_replicate, mass_replicate, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hk)]

lemma credence_replicate {k : ℕ} (hk : k ≠ 0) (h : History O) (A : G → Prop) :
    (S.replicate k).credence h (fun x => A x.1) = S.credence h A := by
  have hj : (S.replicate k).jointMass h (fun x => A x.1) = k * S.jointMass h A :=
    (S.restrict A).mass_replicate k h
  unfold credence
  rw [hj, mass_replicate, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hk)]

end StreamSource

open StreamSource

/-!
## The universal prior
-/

/--
`P_L(q) ∝ 2^{-|q|}`, so `P_L(h) = ∑_{q → h} 2^{-|q|}` (`StreamSource.mass`). This is a
finite stand-in for the uncomputable universal prior: any finite family of programs `Q`,
with code lengths `len` and outputs `run`.
-/
def universalPrior {Q O : Type} (len : Q → ℕ) (run : Q → History O) : StreamSource Q O where
  weight q := (2 : ℝ)⁻¹ ^ len q
  nonneg q := by positivity
  out := run

lemma universalPrior_mass {Q O : Type} [Fintype Q] (len : Q → ℕ) (run : Q → History O)
    (h : History O) :
    (universalPrior len run).mass h = ∑ q, if h <+: run q then (2 : ℝ)⁻¹ ^ len q else 0 :=
  rfl

/-!
## Validation
-/

section Validation

variable {Q G G' O : Type} [Fintype Q] [Fintype G] [Fintype G']

/--
`h` validates the world model `φ` against the universal prior `L` with tolerance `ε`:
for every longer history `h' ≥ h`,
`P_L(h' | h) = (1 - ε) P_φ(h' | h) + ε e(h' | h)` for some error term `e ∈ [0, 1]`.
-/
def Validates (L : StreamSource Q O) (φ : StreamSource G O) (h : History O) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ε ≤ 1 ∧ ∃ e : History O → ℝ, (∀ h', 0 ≤ e h' ∧ e h' ≤ 1) ∧
    ∀ h', h <+: h' → L.cond h h' = (1 - ε) * φ.cond h h' + ε * e h'

variable {L : StreamSource Q O} {φ : StreamSource G O} {φ' : StreamSource G' O}
  {h : History O} {ε : ℝ}

/-- With `ε = 0`, validation means the model predicts exactly like `P_L` from `h` on. -/
theorem validates_zero_iff :
    Validates L φ h 0 ↔ ∀ h', h <+: h' → L.cond h h' = φ.cond h h' := by
  constructor
  · rintro ⟨-, -, e, -, he⟩ h' hp
    simpa using he h' hp
  · intro H
    exact ⟨le_rfl, zero_le_one, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩,
      fun h' hp => by simp [H h' hp]⟩

/-- A model trivially validates against itself (the idealized "validation happened"). -/
theorem validates_refl (φ : StreamSource G O) (h : History O) : Validates φ φ h 0 :=
  validates_zero_iff.mpr (fun _ _ => rfl)

/-- A validated model predicts every future observation within `ε` of `P_L`. -/
theorem Validates.abs_sub_le (hv : Validates L φ h ε) {h' : History O} (hp : h <+: h') :
    |L.cond h h' - φ.cond h h'| ≤ ε := by
  obtain ⟨hε0, -, e, he, heq⟩ := hv
  obtain ⟨he0, he1⟩ := he h'
  have h1 := φ.cond_nonneg h h'
  have h2 := φ.cond_le_one hp
  have hlin : (1 - ε) * φ.cond h h' + ε * e h' - φ.cond h h' = ε * (e h' - φ.cond h h') := by
    ring
  rw [heq h' hp, hlin, abs_mul, abs_of_nonneg hε0]
  have hb : |e h' - φ.cond h h'| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  calc ε * |e h' - φ.cond h h'| ≤ ε * 1 := mul_le_mul_of_nonneg_left hb hε0
    _ = ε := mul_one ε

/-- Validation at tolerance `ε` implies validation at any looser tolerance. -/
theorem Validates.mono (hv : Validates L φ h ε) {ε' : ℝ} (hεε' : ε ≤ ε') (hε'1 : ε' ≤ 1) :
    Validates L φ h ε' := by
  obtain ⟨hε0, -, e, he, heq⟩ := hv
  rcases (le_trans hε0 hεε').eq_or_lt with h0 | hpos
  · have : ε = ε' := by linarith
    subst this
    exact ⟨hε0, hε'1, e, he, heq⟩
  refine ⟨hpos.le, hε'1,
    fun h' => if h <+: h' then ((ε' - ε) * φ.cond h h' + ε * e h') / ε' else 0,
    fun h' => ?_, fun h' hp => ?_⟩
  · by_cases hp : h <+: h'
    · obtain ⟨he0, he1⟩ := he h'
      have h1 := φ.cond_nonneg h h'
      have h2 := φ.cond_le_one hp
      simp only [hp, if_true]
      refine ⟨div_nonneg (by nlinarith) hpos.le, div_le_one_of_le₀ ?_ hpos.le⟩
      nlinarith
    · simp [hp]
  · rw [heq h' hp]
    simp only [hp, if_true]
    field_simp
    ring

/-- Models with identical predictions from `h` on are validated together. -/
theorem validates_congr (H : ∀ h', h <+: h' → φ.cond h h' = φ'.cond h h') :
    Validates L φ h ε ↔ Validates L φ' h ε := by
  constructor
  · rintro ⟨a, b, e, he, heq⟩
    exact ⟨a, b, e, he, fun h' hp => by rw [heq h' hp, H h' hp]⟩
  · rintro ⟨a, b, e, he, heq⟩
    exact ⟨a, b, e, he, fun h' hp => by rw [heq h' hp, ← H h' hp]⟩

/--
**Validation does not validate priors.** Two models with the same streams, whose weights
agree (up to a constant) on every generator consistent with `h`, are validated together,
however differently they weight the counterfactual worlds that `h` has ruled out.
-/
theorem validates_iff_of_agree_on_consistent {φ₁ φ₂ : StreamSource G O} {c : ℝ} (hc : c ≠ 0)
    (hout : φ₂.out = φ₁.out) (hw : ∀ g, h <+: φ₁.out g → φ₂.weight g = c * φ₁.weight g) :
    Validates L φ₁ h ε ↔ Validates L φ₂ h ε :=
  validates_congr (fun _ hp => (cond_eq_of_agree_on_consistent φ₁ φ₂ hc hout hw hp).symm)

/--
**Single universe, multiverse, copied-parallel worlds.** Copying every stream `k > 0` times
multiplies the mass of `h` (the SIA weight) by `k`, but changes no prediction. So the SOA
validates all of them together and has no preference about population size.
-/
theorem validates_replicate_iff {k : ℕ} (hk : k ≠ 0) :
    Validates L (φ.replicate k) h ε ↔ Validates L φ h ε :=
  validates_congr (fun h' _ => cond_replicate φ hk h h')

theorem validates_scale_iff {c : ℝ} (hc : 0 ≤ c) (hc0 : c ≠ 0) :
    Validates L (φ.scale c hc) h ε ↔ Validates L φ h ε :=
  validates_congr (fun h' _ => cond_scale φ hc hc0 h h')

end Validation

/-!
## What validation can and cannot identify

`stopMass s` is the weight of generators whose whole stream is exactly `s`: the model's
**stream marginal**. Validation only compares predictions about streams, so:

- *cannot*: two models with the same stream marginal are validated by exactly the same
  `L`, at every `h` and `ε` (`validates_iff_of_stopMass_eq`), however differently they
  weight the internal variables (worlds, agents) behind each stream;
- *can*: two models validated exactly (`ε = 0`) by the same `L` at `h` agree on every
  proposition that the stream itself settles (`credence_stream_eq_of_validates_zero`).

So observations identify a model, and hence its selector, only up to its stream marginal.
-/

section Identification

variable {Q G G' O : Type} [Fintype Q] [Fintype G] [Fintype G']

/-- Mass is a sum of the stream marginal over all streams extending `h` (any finite `T`
containing all streams of `S`). -/
lemma mass_eq_sum_stopMass (S : StreamSource G O) (T : Finset (History O))
    (hT : ∀ g, S.out g ∈ T) (h : History O) :
    S.mass h = ∑ s ∈ T, if h <+: s then S.stopMass s else 0 := by
  unfold mass stopMass
  calc (∑ g, if h <+: S.out g then S.weight g else 0)
      = ∑ g, ∑ s ∈ T, if S.out g = s then (if h <+: s then S.weight g else 0) else 0 := by
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [Finset.sum_ite_eq]
        simp [hT g]
    _ = ∑ s ∈ T, ∑ g, if S.out g = s then (if h <+: s then S.weight g else 0) else 0 :=
        Finset.sum_comm
    _ = ∑ s ∈ T, if h <+: s then ∑ g, (if S.out g = s then S.weight g else 0) else 0 := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        by_cases hs : h <+: s <;> simp [hs]

/-- Models with the same stream marginal give every history the same mass. -/
theorem mass_eq_of_stopMass_eq {φ : StreamSource G O} {φ' : StreamSource G' O}
    (H : ∀ s, φ.stopMass s = φ'.stopMass s) (h : History O) : φ.mass h = φ'.mass h := by
  let T := Finset.univ.image φ.out ∪ Finset.univ.image φ'.out
  rw [mass_eq_sum_stopMass φ T (fun g => by simp [T]),
    mass_eq_sum_stopMass φ' T (fun g => by simp [T])]
  simp [H]

/--
**Validation cannot see behind the stream marginal.** Two world models whose generators
produce the same streams with the same total weights are validated by exactly the same
`L`, at every history and tolerance. In particular, two selectors that split a world's mass
differently among agents with identical streams cannot be told apart by any observation.
-/
theorem validates_iff_of_stopMass_eq {L : StreamSource Q O} {φ : StreamSource G O}
    {φ' : StreamSource G' O} (H : ∀ s, φ.stopMass s = φ'.stopMass s) {h : History O} {ε : ℝ} :
    Validates L φ h ε ↔ Validates L φ' h ε :=
  validates_congr (fun h' _ => by simp [StreamSource.cond, mass_eq_of_stopMass_eq H])

/-- The stream marginal given `h` is a difference of predictions. -/
lemma stopMass_div_mass [Fintype O] (S : StreamSource G O) (h s : History O) :
    S.stopMass s / S.mass h = S.cond h s - ∑ o, S.cond h (s ++ [o]) := by
  unfold StreamSource.cond
  rw [← Finset.sum_div, ← sub_div]
  congr 1
  linarith [S.mass_eq_sum_extend_add_stop s]

/-- Restricting to a property of the stream keeps exactly the streams with that property. -/
lemma stopMass_restrict_out (S : StreamSource G O) (B : History O → Prop) (s : History O) :
    (S.restrict (fun g => B (S.out g))).stopMass s = if B s then S.stopMass s else 0 := by
  unfold stopMass restrict
  by_cases hB : B s
  · simp only [hB, if_true]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    by_cases hg : S.out g = s <;> simp [hg, hB]
  · simp only [hB, if_false]
    refine Finset.sum_eq_zero (fun g _ => ?_)
    by_cases hg : S.out g = s <;> simp [hg, hB]

/-- The credence in a stream property, as a sum of the stream marginal given `h`. -/
lemma credence_stream (S : StreamSource G O) (T : Finset (History O))
    (hT : ∀ g, S.out g ∈ T) (h : History O) (B : History O → Prop) :
    S.credence h (fun g => B (S.out g))
      = ∑ s ∈ T, if h <+: s ∧ B s then S.stopMass s / S.mass h else 0 := by
  unfold credence jointMass
  rw [mass_eq_sum_stopMass (S.restrict _) T (fun g => hT g) h, Finset.sum_div]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [stopMass_restrict_out]
  by_cases h1 : h <+: s <;> by_cases h2 : B s <;> simp [h1, h2]

/-- Models with the same predictions from `h` on agree on every stream property. -/
theorem credence_stream_eq_of_cond_eq [Fintype O] {φ : StreamSource G O}
    {φ' : StreamSource G' O} {h : History O}
    (H : ∀ h', h <+: h' → φ.cond h h' = φ'.cond h h') (B : History O → Prop) :
    φ.credence h (fun g => B (φ.out g)) = φ'.credence h (fun g => B (φ'.out g)) := by
  let T := Finset.univ.image φ.out ∪ Finset.univ.image φ'.out
  rw [credence_stream φ T (fun g => by simp [T]), credence_stream φ' T (fun g => by simp [T])]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  split_ifs with hs
  · rw [stopMass_div_mass, stopMass_div_mass, H s hs.1]
    congr 1
    exact Finset.sum_congr rfl (fun o _ => H _ (hs.1.trans (List.prefix_append s [o])))
  · rfl

/--
**What validation does identify.** Two world models validated exactly by the same `L` at
`h` agree on every proposition settled by the stream itself (its continuation, whether and
when it stops). They may still disagree on anything the stream does not settle.
-/
theorem credence_stream_eq_of_validates_zero [Fintype O] {L : StreamSource Q O}
    {φ : StreamSource G O} {φ' : StreamSource G' O} {h : History O}
    (h₁ : Validates L φ h 0) (h₂ : Validates L φ' h 0) (B : History O → Prop) :
    φ.credence h (fun g => B (φ.out g)) = φ'.credence h (fun g => B (φ'.out g)) :=
  credence_stream_eq_of_cond_eq
    (fun h' hp => (validates_zero_iff.mp h₁ h' hp).symm.trans (validates_zero_iff.mp h₂ h' hp)) B

end Identification

/-!
## Centered world models
-/

section Centered

variable {W P O : Type} [Centered W P] [Fintype W] [Fintype P]

/--
A centered model is a stream source whose generators are centered states: each
perspective `p` is weighted by `jointWeight π σ p` and produces the stream `M.obs p`.
Conversely, every world model over centered states is of this form, with a selector
derived from the model (`centeredSource_derived`).
-/
def centeredSource (π : WorldPrior W) (σ : Selector W P) (M : Model W P (History O)) :
    StreamSource P O where
  weight := jointWeight π σ
  nonneg _ := mul_nonneg (π.nonneg _) (σ.nonneg _ _)
  out := M.obs

/-- Centered evidence "my stream so far is `h`". -/
def extendsHistory (M : Model W P (History O)) (h : History O) : Evidence P :=
  fun p => h <+: M.obs p

variable (π : WorldPrior W) (σ : Selector W P) (M : Model W P (History O)) (h : History O)

theorem centeredSource_mass :
    (centeredSource π σ M).mass h = evidenceMass π σ (extendsHistory M h) := by
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases h1 : h <+: M.obs p <;> simp [centeredSource, postWeight, extendsHistory, h1]

/-- The SOA credence of a centered model is the `centeredPosterior` on `extendsHistory`. -/
theorem centeredSource_credence (A : Evidence P) :
    (centeredSource π σ M).credence h A = centeredPosterior π σ (extendsHistory M h) A := by
  have hJ : (centeredSource π σ M).jointMass h A
      = ∑ p, if A p then postWeight π σ (extendsHistory M h) p else 0 := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases h1 : h <+: M.obs p <;> by_cases h2 : A p <;>
      simp [restrict, centeredSource, postWeight, extendsHistory, h1, h2]
  rw [credence, hJ, centeredSource_mass, centeredPosterior]
  split_ifs with hZ <;> simp [hZ]

/-- The SOA credence in a world is the existing `worldPosterior`. -/
theorem centeredSource_credence_world (w : W) :
    (centeredSource π σ M).credence h (fun p => Centered.worldOf p = w)
      = worldPosterior π σ (extendsHistory M h) w := by
  rw [centeredSource_credence]
  unfold centeredPosterior worldPosterior worldPosteriorNZ worldMassNumerator
  dsimp only
  split_ifs <;> simp [Finset.sum_filter]

/-!
### Deriving the selector from a world model

A world model over centered states assigns weight to (world, agent) pairs directly. It
factors as world marginal × within-world share. The share is the derived selector:

- `worldMass φ w`: the total weight of `w`'s centered states (the derived prior);
- `derivedSelector φ`: each agent's share of its world's weight;
- `centeredSource_derived`: `φ` *is* the centered model with that prior and selector;
- `derivedSelector_unique`: any prior and selector reproducing `φ` have the same shares on
  every world of positive weight. Only the split of scale between prior and selector is
  conventional, and the derived pair fixes it by normalizing the shares.

So given a world model the selector is derived, not chosen. What the model does not fix is
only what the observations do not fix either (`validates_iff_of_stopMass_eq`): which world
model to adopt.
-/

/-- World marginal of a world model: the total weight of the world's centered states. -/
def worldMass (φ : StreamSource P O) (w : W) : ℝ :=
  ∑ p, if Centered.worldOf p = w then φ.weight p else 0

omit [Fintype W] in
lemma worldMass_nonneg (φ : StreamSource P O) (w : W) : 0 ≤ worldMass φ w :=
  Finset.sum_nonneg (fun p _ => by split_ifs <;> simp [φ.nonneg p])

omit [Fintype W] in
lemma weight_le_worldMass (φ : StreamSource P O) (p : P) :
    φ.weight p ≤ worldMass φ (Centered.worldOf (W := W) p) := by
  have := Finset.single_le_sum
    (f := fun q => if Centered.worldOf (W := W) q = Centered.worldOf p then φ.weight q else 0)
    (fun q _ => by dsimp only; split_ifs <;> simp [φ.nonneg q]) (Finset.mem_univ p)
  simpa [worldMass] using this

lemma sum_worldMass (φ : StreamSource P O) : ∑ w : W, worldMass φ w = ∑ p, φ.weight p := by
  unfold worldMass
  rw [Finset.sum_comm]
  simp

/-- The derived prior: the world marginal of `φ`. -/
def derivedPrior (φ : StreamSource P O) (hpos : 0 < ∑ p, φ.weight p) : WorldPrior W where
  weight := worldMass φ
  nonneg := worldMass_nonneg φ
  nonzero_total := by rw [sum_worldMass]; exact hpos

/-- The derived selector: each agent's share of its world's weight. -/
def derivedSelector (φ : StreamSource P O) : Selector W P where
  locWeight w p := if Centered.worldOf p = w then φ.weight p / worldMass φ w else 0
  nonneg w p := by
    split_ifs
    · exact div_nonneg (φ.nonneg p) (worldMass_nonneg φ w)
    · exact le_rfl
  supports_center w p h := by simp [h]

/-- The derived observation model: each agent sees its own stream. -/
def derivedModel (φ : StreamSource P O) : Model W P (History O) where
  obs := φ.out

omit [Fintype W] [Fintype P] in
lemma _root_.Anthropics.StreamSource.ext' {G : Type} {S T : StreamSource G O}
    (hw : S.weight = T.weight) (ho : S.out = T.out) : S = T := by
  cases S
  cases T
  subst hw ho
  rfl

theorem jointWeight_derived (φ : StreamSource P O) (hpos : 0 < ∑ p, φ.weight p) (p : P) :
    jointWeight (derivedPrior (W := W) φ hpos) (derivedSelector φ) p = φ.weight p := by
  simp only [jointWeight, derivedPrior, derivedSelector, if_true]
  by_cases h0 : worldMass φ (Centered.worldOf (W := W) p) = 0
  · have : φ.weight p = 0 :=
      le_antisymm (h0 ▸ weight_le_worldMass (W := W) φ p) (φ.nonneg p)
    simp [h0, this]
  · field_simp

/-- **Every world model is a centered model**, with the derived prior and selector. -/
theorem centeredSource_derived (φ : StreamSource P O) (hpos : 0 < ∑ p, φ.weight p) :
    centeredSource (derivedPrior (W := W) φ hpos) (derivedSelector φ) (derivedModel φ) = φ :=
  StreamSource.ext' (funext (jointWeight_derived φ hpos)) rfl

/-- So the SOA credences of any world model are centered posteriors under its derived
selector. -/
theorem credence_eq_centeredPosterior_derived (φ : StreamSource P O)
    (hpos : 0 < ∑ p, φ.weight p) (h : History O) (A : Evidence P) :
    φ.credence h A = centeredPosterior (derivedPrior (W := W) φ hpos) (derivedSelector φ)
      (extendsHistory (derivedModel (W := W) φ) h) A := by
  have := centeredSource_credence (derivedPrior (W := W) φ hpos) (derivedSelector φ)
    (derivedModel (W := W) φ) h A
  rwa [centeredSource_derived] at this

/--
**The derived selector is unique** up to the per-world scale it trades with the prior: if a
prior `π` and a selector `σ` reproduce the weights of `φ`, then on every world of positive
weight, `σ`'s normalized shares are the derived ones.
-/
theorem derivedSelector_unique {φ : StreamSource P O} {π : WorldPrior W} {σ : Selector W P}
    (hw : ∀ p, jointWeight π σ p = φ.weight p) {w : W} {p : P}
    (hp : Centered.worldOf p = w) (h0 : worldMass φ w ≠ 0) :
    σ.locWeight w p / ∑ q, (if Centered.worldOf q = w then σ.locWeight w q else 0)
      = (derivedSelector φ).locWeight w p := by
  subst hp
  have hM : worldMass φ (Centered.worldOf (W := W) p)
      = π.weight (Centered.worldOf p) * ∑ q, (if Centered.worldOf (W := W) q
          = Centered.worldOf p then σ.locWeight (Centered.worldOf p) q else 0) := by
    unfold worldMass
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    split_ifs with hq
    · rw [← hw q, jointWeight, hq]
    · simp
  have hπ : π.weight (Centered.worldOf p) ≠ 0 := by
    intro h
    apply h0
    rw [hM, h, zero_mul]
  simp only [derivedSelector, if_true]
  rw [hM, ← hw p, jointWeight, mul_div_mul_left _ _ hπ]

end Centered

/-!
## Anthropic and post-anthropic situations
-/

section Situations

variable {Q P O V : Type} [Fintype Q] [Fintype P]

/--
Given `h`, the model is uncertain *which agent it is within some world*: two distinct live
centered states of the same world are both consistent with `h`.
-/
def AnthropicallyUncertain (W : Type) [Centered W P] (φ : StreamSource P O)
    (h : History O) : Prop :=
  ∃ p q : P, p ≠ q ∧ Centered.worldOf (W := W) p = Centered.worldOf q ∧
    h <+: φ.out p ∧ h <+: φ.out q ∧ 0 < φ.weight p ∧ 0 < φ.weight q

/-- **Anthropic uncertainty situation** (§1.5): `h` validates `φ`, and `φ` is anthropically
uncertain given `h`. -/
def AnthropicSituation (W : Type) [Centered W P] (L : StreamSource Q O)
    (φ : StreamSource P O) (h : History O) (ε : ℝ) : Prop :=
  Validates L φ h ε ∧ AnthropicallyUncertain W φ h

/-- The variable `var` separates two live agents of the same world. -/
def EncodesAnthropicUncertainty (W : Type) [Centered W P] (φ : StreamSource P O)
    (var : P → V) (a b : V) : Prop :=
  ∃ p q : P, Centered.worldOf (W := W) p = Centered.worldOf q ∧ var p = a ∧ var q = b ∧
    0 < φ.weight p ∧ 0 < φ.weight q

/--
**Post-anthropic uncertainty situation** (§1.8), for agents with histories `hA`, `hB`:
1. `hA` validates `φ_{var = a}`;
2. `hB` validates `φ_{var = b}`;
3. `var` encodes anthropic uncertainty in `φ`;
4. some `f` with `f hA = hB` is of low complexity in `L` (the abstract predicate `Simple`).
-/
def PostAnthropicSituation (W : Type) [Centered W P] (L : StreamSource Q O)
    (φ : StreamSource P O) (var : P → V) (a b : V) (hA hB : History O) (ε : ℝ)
    (Simple : (History O → History O) → Prop) : Prop :=
  Validates L (φ.restrict (fun p => var p = a)) hA ε ∧
  Validates L (φ.restrict (fun p => var p = b)) hB ε ∧
  EncodesAnthropicUncertainty W φ var a b ∧
  ∃ f, Simple f ∧ f hA = hB

end Situations

end
end Anthropics
