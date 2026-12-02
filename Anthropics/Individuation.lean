import Anthropics.SOA
import Anthropics.PBR

open Classical
open BigOperators

namespace Anthropics
noncomputable section

/-!
# Individuation: what "my stream" commits to

A `Selector` makes explicit how a world's mass is spread over its centered states. It
leaves implicit *what* those centered states are. In `Core` they are observer-moments
(Beauty's awakenings `HM, TM, TT`). In the SOA they are whole streams (lives). Turning a
world into streams takes further choices that the observations do not make. This file
names them:

1. **Moments.** The base type `M` holds observer-moments, centered in worlds, with a
   momentary observation (an ordinary `Model W M O`).
2. **`Individuation`: which moment continues which.** A forest given by `parent`.
   - *Identity over time:* no `parent` link means a new subject starts (memory erasure).
   - *Fission:* a moment with several children.
   - *What a stream is:* a subject is a **leaf**, and its stream is the observations along
     its unique path from a root (`pathTo`, `streamOf`). Before a fission, the two
     subjects share their past moments (Lewis's "two persons all along", made explicit).
   - The past is never ambiguous: moments on one path are told apart by their position
     (`eq_of_mem_pathTo`). Only the future (which branch) and the roots (which life) are
     open.
3. **`Flow`: how weight moves through the forest.** `share m` is the weight of `m` relative
   to its parent (for a root: relative to its world). The weight of a leaf is the world
   prior times the product of shares along its path. Two named flows:
   - `splitFlow`: siblings share equally. It is `Conserving`: the weight of a past moment
     equals the total weight of its future lives, whatever the branching
     (`lifeWeight_conserving`), and world priors are preserved (`worldMass_subjects_split`);
   - `copyFlow`: every continuation gets full weight (SIA-style). The weight of a past
     moment grows with the number of its future lives (`lifeWeight_copy`, "backward
     inflation"), and world weights get multiplied by the number of lives
     (`worldMass_subjects_copy`).
4. **Candidates.** A predicate `C` on subjects (leaves): which lives could be mine. This
   is the reference class, now a named parameter.

From these, a `Selector` is *derived* (`leafSelector`), and the SOA stream source of the
individuated model is a `centeredSource` (`subjects_eq_centeredSource`), so all SOA, SSA,
SIA and PBR machinery applies. A plain selector model is the special case of the trivial
individuation, where every moment is its own subject (`trivial_subjects_eq`).

**The "now" lemma** (`now_lemma`, `now_conserving`). The SOA locates "now" by the length of
the history; moment-based theories locate it by the moment. For questions about the present
or past, the SOA's credence equals a moment-level credence with each moment weighted by its
`lifeWeight`. Under a conserving flow with all subjects candidates, that is the ordinary
centered posterior with the flow itself as selector (`flowSelector`): present-tense
credences do not depend on future branching. Under `copyFlow` they do.

**Not covered: fusion.** A forest gives every moment at most one predecessor, so it cannot
represent merging (e.g. two people's memories combined into one later moment). Supporting
fusion would need a DAG and a sum over paths instead of a leaf per subject; the past would
then no longer be unique, which breaks `eq_of_mem_pathTo`.
-/

/-- Which moment continues which: a finite forest of observer-moments within worlds. -/
structure Individuation (W M : Type) [Centered W M] where
  /-- The moment this one continues, if any. `none` means a new subject starts here. -/
  parent : M → Option M
  /-- A rank that strictly increases along continuations (makes the forest well-founded). -/
  depth : M → ℕ
  depth_lt : ∀ m p, parent m = some p → depth p < depth m
  same_world : ∀ m p, parent m = some p → Centered.worldOf (W := W) p = Centered.worldOf m

/-- How weight moves through the forest: each moment's share relative to its parent (or,
for a root, relative to its world). -/
structure Flow (M : Type) where
  share : M → ℝ
  nonneg : ∀ m, 0 ≤ share m

/-- Every continuation keeps the full weight of its parent (SIA-style). -/
def copyFlow (M : Type) : Flow M where
  share _ := 1
  nonneg _ := zero_le_one

/-- A selector read as a flow on an individuation where every moment is a root. -/
def Flow.ofSelector {W M : Type} [Centered W M] (σ : Selector W M) : Flow M where
  share m := σ.locWeight (Centered.worldOf m) m
  nonneg _ := σ.nonneg _ _

lemma Selector.ext_locWeight {W M : Type} [Centered W M] {σ τ : Selector W M}
    (h : σ.locWeight = τ.locWeight) : σ = τ := by
  cases σ
  cases τ
  subst h
  rfl

namespace Individuation

variable {W M O : Type} [Centered W M] (I : Individuation W M)

/-!
## Paths, streams and the uniqueness of the past
-/

/-- The moments from the root to `m`. -/
def pathTo (m : M) : List M :=
  match _hp : I.parent m with
  | none => [m]
  | some p => pathTo p ++ [m]
termination_by I.depth m
decreasing_by exact I.depth_lt m p ‹_›

lemma pathTo_of_none {m : M} (h : I.parent m = none) : I.pathTo m = [m] := by
  rw [pathTo]
  split <;> simp_all

lemma pathTo_of_some {m p : M} (h : I.parent m = some p) :
    I.pathTo m = I.pathTo p ++ [m] := by
  rw [pathTo]
  split <;> simp_all

/-- Induction along `parent`. -/
theorem induction_parent {motive : M → Prop}
    (root : ∀ m, I.parent m = none → motive m)
    (step : ∀ m p, I.parent m = some p → motive p → motive m) (m : M) : motive m := by
  induction hd : I.depth m using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    cases hp : I.parent m with
    | none => exact root m hp
    | some p => exact step m p hp (ih (I.depth p) (hd ▸ I.depth_lt m p hp) p rfl)

lemma exists_pathTo_eq_concat (m : M) : ∃ q, I.pathTo m = q ++ [m] := by
  cases hp : I.parent m with
  | none => exact ⟨[], by rw [I.pathTo_of_none hp]; rfl⟩
  | some p => exact ⟨I.pathTo p, I.pathTo_of_some hp⟩

lemma mem_pathTo_self (m : M) : m ∈ I.pathTo m := by
  obtain ⟨q, hq⟩ := I.exists_pathTo_eq_concat m
  simp [hq]

lemma prefix_of_mem_pathTo {c l : M} (hc : c ∈ I.pathTo l) : I.pathTo c <+: I.pathTo l := by
  induction l using I.induction_parent with
  | root l hl =>
    rw [I.pathTo_of_none hl] at hc ⊢
    simp only [List.mem_singleton] at hc
    subst hc
    rw [I.pathTo_of_none hl]
  | step l p hl ih =>
    rw [I.pathTo_of_some hl] at hc ⊢
    rcases List.mem_append.mp hc with hc | hc
    · exact (ih hc).trans (List.prefix_append _ _)
    · simp only [List.mem_singleton] at hc
      subst hc
      rw [I.pathTo_of_some hl]

lemma mem_pathTo_of_prefix {c l : M} (h : I.pathTo c <+: I.pathTo l) : c ∈ I.pathTo l :=
  h.subset (I.mem_pathTo_self c)

/-- **The past is unique.** Two moments on one path at the same position are equal. -/
theorem eq_of_mem_pathTo {c c' l : M} (hc : c ∈ I.pathTo l) (hc' : c' ∈ I.pathTo l)
    (hlen : (I.pathTo c).length = (I.pathTo c').length) : c = c' := by
  have heq : I.pathTo c = I.pathTo c' :=
    (List.prefix_of_prefix_length_le (I.prefix_of_mem_pathTo hc) (I.prefix_of_mem_pathTo hc')
      hlen.le).eq_of_length hlen
  obtain ⟨q, hq⟩ := I.exists_pathTo_eq_concat c
  obtain ⟨q', hq'⟩ := I.exists_pathTo_eq_concat c'
  have := congrArg List.getLast? heq
  rw [hq, hq'] at this
  simpa using this

lemma length_pathTo_of_some {c m : M} (h : I.parent c = some m) :
    (I.pathTo c).length = (I.pathTo m).length + 1 := by
  rw [I.pathTo_of_some h]
  simp

lemma length_pathTo_of_none {r : M} (h : I.parent r = none) : (I.pathTo r).length = 1 := by
  rw [I.pathTo_of_none h]
  rfl

lemma worldOf_of_mem_pathTo {c l : M} (hc : c ∈ I.pathTo l) :
    Centered.worldOf (W := W) c = Centered.worldOf l := by
  induction l using I.induction_parent with
  | root l hl =>
    rw [I.pathTo_of_none hl] at hc
    simp only [List.mem_singleton] at hc
    rw [hc]
  | step l p hl ih =>
    rw [I.pathTo_of_some hl] at hc
    rcases List.mem_append.mp hc with hc | hc
    · rw [ih hc, I.same_world l p hl]
    · simp only [List.mem_singleton] at hc
      rw [hc]

lemma parent_mem_pathTo {c m l : M} (h : I.parent c = some m) (hc : c ∈ I.pathTo l) :
    m ∈ I.pathTo l := by
  have hp := I.prefix_of_mem_pathTo hc
  rw [I.pathTo_of_some h] at hp
  exact (List.prefix_append _ _).trans hp |>.subset (I.mem_pathTo_self m)

lemma exists_child_mem_pathTo {m l : M} (hm : m ∈ I.pathTo l) (hne : m ≠ l) :
    ∃ c, I.parent c = some m ∧ c ∈ I.pathTo l := by
  induction l using I.induction_parent with
  | root l hl =>
    rw [I.pathTo_of_none hl] at hm
    exact absurd (List.mem_singleton.mp hm) hne
  | step l p hl ih =>
    have hmp : m ∈ I.pathTo p := by
      rw [I.pathTo_of_some hl] at hm
      rcases List.mem_append.mp hm with h | h
      · exact h
      · exact absurd (List.mem_singleton.mp h) hne
    by_cases hmeq : m = p
    · subst hmeq
      exact ⟨l, hl, I.mem_pathTo_self l⟩
    · obtain ⟨c, hc, hcp⟩ := ih hmp hmeq
      refine ⟨c, hc, ?_⟩
      rw [I.pathTo_of_some hl]
      exact List.mem_append_left _ hcp

lemma exists_root_mem_pathTo (l : M) : ∃ r ∈ I.pathTo l, I.parent r = none := by
  induction l using I.induction_parent with
  | root l hl => exact ⟨l, I.mem_pathTo_self l, hl⟩
  | step l p hl ih =>
    obtain ⟨r, hr, hr0⟩ := ih
    refine ⟨r, ?_, hr0⟩
    rw [I.pathTo_of_some hl]
    exact List.mem_append_left _ hr

/-- Every nonempty prefix of a path is the path to some moment on it. -/
lemma exists_eq_pathTo_of_prefix {q : List M} {l : M} (hq : q <+: I.pathTo l) (hne : q ≠ []) :
    ∃ m ∈ I.pathTo l, q = I.pathTo m := by
  induction l using I.induction_parent with
  | root l hl =>
    rw [I.pathTo_of_none hl] at hq ⊢
    refine ⟨l, List.mem_singleton_self l, ?_⟩
    rw [I.pathTo_of_none hl]
    apply hq.eq_of_length
    have h1 := hq.length_le
    have h2 : q.length ≠ 0 := by simpa using hne
    simp only [List.length_singleton] at h1 ⊢
    omega
  | step l p hl ih =>
    rw [I.pathTo_of_some hl] at hq
    rcases List.prefix_concat_iff.mp hq with h | h
    · exact ⟨l, I.mem_pathTo_self l, by rw [h, I.pathTo_of_some hl]⟩
    · obtain ⟨m, hm, hqm⟩ := ih h
      refine ⟨m, ?_, hqm⟩
      rw [I.pathTo_of_some hl]
      exact List.mem_append_left _ hm

/-- The stream of a moment: the observations along its path. For a leaf, a whole life. -/
def streamOf (Mo : Model W M O) (m : M) : History O := (I.pathTo m).map Mo.obs

variable (Mo : Model W M O)

lemma length_streamOf (m : M) : (I.streamOf Mo m).length = (I.pathTo m).length := by
  simp [streamOf]

lemma streamOf_prefix {c l : M} (hc : c ∈ I.pathTo l) : I.streamOf Mo c <+: I.streamOf Mo l :=
  (I.prefix_of_mem_pathTo hc).map Mo.obs

/-- A nonempty history that a life has gone through was the stream of one of its moments. -/
lemma exists_mem_streamOf_eq {h : History O} {l : M} (hh : h ≠ [])
    (hp : h <+: I.streamOf Mo l) : ∃ m ∈ I.pathTo l, I.streamOf Mo m = h := by
  set q := (I.pathTo l).take h.length
  have hqh : q.map Mo.obs = h := by
    rw [List.map_take]
    exact (List.prefix_iff_eq_take.mp hp).symm
  have hqne : q ≠ [] := by
    rintro hq
    rw [hq] at hqh
    exact hh hqh.symm
  obtain ⟨m, hm, hqm⟩ := I.exists_eq_pathTo_of_prefix (List.take_prefix _ _) hqne
  exact ⟨m, hm, by rw [streamOf, ← hqm, hqh]⟩

/-- A subject is a moment with no continuation: a whole life. -/
def IsLeaf (m : M) : Prop := ∀ c, I.parent c ≠ some m

/-!
## Flows
-/

/-- The weight of a moment relative to its world: the product of shares along its path. -/
def flowWeight (F : Flow M) (m : M) : ℝ :=
  match _hp : I.parent m with
  | none => F.share m
  | some p => flowWeight F p * F.share m
termination_by I.depth m
decreasing_by exact I.depth_lt m p ‹_›

variable (F : Flow M)

lemma flowWeight_of_none {m : M} (h : I.parent m = none) : I.flowWeight F m = F.share m := by
  rw [flowWeight]
  split <;> simp_all

lemma flowWeight_of_some {m p : M} (h : I.parent m = some p) :
    I.flowWeight F m = I.flowWeight F p * F.share m := by
  rw [flowWeight]
  split <;> simp_all

lemma flowWeight_nonneg (m : M) : 0 ≤ I.flowWeight F m := by
  induction m using I.induction_parent with
  | root m hm => rw [I.flowWeight_of_none F hm]; exact F.nonneg m
  | step m p hm ih => rw [I.flowWeight_of_some F hm]; exact mul_nonneg ih (F.nonneg m)

@[simp] lemma flowWeight_copy (m : M) : I.flowWeight (copyFlow M) m = 1 := by
  induction m using I.induction_parent with
  | root m hm => rw [I.flowWeight_of_none _ hm]; rfl
  | step m p hm ih => rw [I.flowWeight_of_some _ hm, ih]; simp [copyFlow]

variable [Fintype M]

/-- The children's shares of every branching moment sum to `1`. -/
def Conserving : Prop :=
  ∀ m, (∃ c, I.parent c = some m) → ∑ c, (if I.parent c = some m then F.share c else 0) = 1

/-- The root shares of every world that has roots sum to `1`. -/
def RootNormalized : Prop :=
  ∀ w : W, (∃ r, I.parent r = none ∧ Centered.worldOf r = w) →
    ∑ r, (if I.parent r = none ∧ Centered.worldOf r = w then F.share r else 0) = 1

/-- Moments with the same parent (roots: the roots of the same world). -/
def siblings (m : M) : Finset M :=
  Finset.univ.filter (fun c => I.parent c = I.parent m ∧
    Centered.worldOf (W := W) c = Centered.worldOf m)

lemma mem_siblings_self (m : M) : m ∈ I.siblings m := by simp [siblings]

/-- Siblings share equally (SSA-style within a world, and at every branching). -/
def splitFlow : Flow M where
  share m := 1 / (I.siblings m).card
  nonneg _ := div_nonneg zero_le_one (Nat.cast_nonneg _)

/-- Summing a constant over a nonempty filter whose elements all see that filter. -/
private lemma sum_inv_card (P : M → Prop) {dP : DecidablePred P} (S : M → Finset M) (c0 : M)
    (h0 : P c0)
    (hS : ∀ c, P c → S c = Finset.univ.filter P) :
    ∑ c, (if P c then (1 : ℝ) / (S c).card else 0) = 1 := by
  have hS' : ∀ c, (if P c then (1 : ℝ) / (S c).card else 0)
      = if P c then (1 : ℝ) / (Finset.univ.filter P).card else 0 := by
    intro c
    by_cases hc : P c
    · rw [if_pos hc, if_pos hc, hS c hc]
    · rw [if_neg hc, if_neg hc]
  rw [Finset.sum_congr rfl (fun c _ => hS' c), ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul]
  have hne : ((Finset.univ.filter P).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h0⟩))
  field_simp

theorem splitFlow_conserving : I.Conserving I.splitFlow := by
  unfold Conserving
  rintro m ⟨c0, hc0⟩
  refine sum_inv_card (fun c => I.parent c = some m) I.siblings c0 hc0 (fun c hc => ?_)
  ext c'
  simp only [siblings, Finset.mem_filter, Finset.mem_univ, true_and, hc]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, by rw [← I.same_world c' m h, I.same_world c m hc]⟩

theorem splitFlow_rootNormalized : I.RootNormalized I.splitFlow := by
  unfold RootNormalized
  rintro w ⟨r0, hr0, hw0⟩
  refine sum_inv_card (fun r => I.parent r = none ∧ Centered.worldOf r = w) I.siblings r0
    ⟨hr0, hw0⟩ (fun r hr => ?_)
  ext c
  simp [siblings, hr.1, hr.2]


/-!
## Subjects, the derived selector, and the bridge to the SOA
-/

variable [Fintype W] (π : WorldPrior W) (C : M → Prop)

/-- The weight of a subject: candidate leaves only, world prior times flow weight. -/
def leafWeight (l : M) : ℝ :=
  if I.IsLeaf l ∧ C l then π.weight (Centered.worldOf l) * I.flowWeight F l else 0

omit [Fintype M] in
lemma leafWeight_nonneg (l : M) : 0 ≤ I.leafWeight F π C l := by
  unfold leafWeight
  split_ifs
  · exact mul_nonneg (π.nonneg _) (I.flowWeight_nonneg F l)
  · exact le_rfl

omit [Fintype M] in
lemma leafWeight_eq_zero_of_not_leaf {l : M} (hl : ¬ I.IsLeaf l) : I.leafWeight F π C l = 0 := by
  simp [leafWeight, hl]

/-- The SOA stream source of an individuated model: one generator per subject. -/
def subjects : StreamSource M O where
  weight := I.leafWeight F π C
  nonneg := I.leafWeight_nonneg F π C
  out := I.streamOf Mo

/-- The selector derived from individuation, flow and candidates: subjects only. -/
def leafSelector : Selector W M where
  locWeight w l := if Centered.worldOf l = w ∧ I.IsLeaf l ∧ C l then I.flowWeight F l else 0
  nonneg w l := by
    split_ifs
    · exact I.flowWeight_nonneg F l
    · exact le_rfl
  supports_center w l h := by simp [h]

/-- The observation model of subjects: their streams. -/
def streamModel : Model W M (History O) where
  obs := I.streamOf Mo

omit [Fintype M] in
/-- **Bridge.** An individuated model is a centered model with the derived selector. -/
theorem subjects_eq_centeredSource :
    I.subjects Mo F π C = centeredSource π (I.leafSelector F C) (I.streamModel Mo) := by
  refine StreamSource.ext' (funext fun l => ?_) rfl
  simp only [subjects, centeredSource, leafWeight, jointWeight, leafSelector, true_and]
  split_ifs <;> simp

/-- The moment-level selector: each moment weighted by its flow weight. -/
def flowSelector : Selector W M where
  locWeight w m := if Centered.worldOf m = w then I.flowWeight F m else 0
  nonneg w m := by
    split_ifs
    · exact I.flowWeight_nonneg F m
    · exact le_rfl
  supports_center w m h := by simp [h]

/-- The weight of a moment as a past: the total weight of the subjects whose life passes
through it. -/
def lifeWeight (m : M) : ℝ :=
  ∑ l, if m ∈ I.pathTo l then I.leafWeight F π C l else 0

omit [Fintype W] in
/-- Regroup a sum over lives by the unique moment on each path with property `P`. Lives
with `f l = 0` may be ignored. Generic in the decidability instances, so that it applies to
sums however their conditions were elaborated. -/
lemma sum_regroup (P Q : M → Prop) [DecidablePred P] {dQ : DecidablePred Q}
    [∀ c l, Decidable (c ∈ I.pathTo l)] (f : M → ℝ)
    (hQ : ∀ l, f l ≠ 0 → (Q l ↔ ∃ c ∈ I.pathTo l, P c))
    (huniq : ∀ l c c', c ∈ I.pathTo l → c' ∈ I.pathTo l → P c → P c' → c = c') :
    ∑ l, (if Q l then f l else 0)
      = ∑ c, (if P c then ∑ l, (if c ∈ I.pathTo l then f l else 0) else 0) := by
  have hc : ∀ c, (if P c then ∑ l, (if c ∈ I.pathTo l then f l else 0) else 0)
      = ∑ l, (if P c ∧ c ∈ I.pathTo l then f l else 0) := by
    intro c
    by_cases hP : P c
    · rw [if_pos hP]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      by_cases hm : c ∈ I.pathTo l <;> simp [hP, hm]
    · rw [if_neg hP]
      simp [hP]
  rw [Finset.sum_congr rfl (fun c _ => hc c), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  by_cases hf : f l = 0
  · simp [hf]
  by_cases hex : ∃ c ∈ I.pathTo l, P c
  · rw [if_pos ((hQ l hf).mpr hex)]
    obtain ⟨c0, hc0, hP0⟩ := hex
    rw [Finset.sum_eq_single c0]
    · simp [hP0, hc0]
    · intro c _ hne
      rw [if_neg]
      rintro ⟨hP, hm⟩
      exact hne (huniq l c c0 hm hc0 hP hP0)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg (fun hq => hex ((hQ l hf).mp hq))]
    refine (Finset.sum_eq_zero (fun c _ => ?_)).symm
    rw [if_neg]
    rintro ⟨hP, hm⟩
    exact hex ⟨c, hm, hP⟩

/--
**No backward inflation.** Under a conserving flow with every subject a candidate, the
weight of a moment as a past equals its own weight: world prior times flow weight. How
often its future branches does not change it.
-/
theorem lifeWeight_conserving (hF : I.Conserving F) (hC : ∀ l, C l) (m : M) :
    I.lifeWeight F π C m = π.weight (Centered.worldOf m) * I.flowWeight F m := by
  set D := Finset.univ.sup I.depth
  suffices H : ∀ n, ∀ m, D - I.depth m = n →
      I.lifeWeight F π C m = π.weight (Centered.worldOf m) * I.flowWeight F m from
    H _ m rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro m hn
  by_cases hleaf : I.IsLeaf m
  · -- a leaf: only itself passes through it
    unfold lifeWeight
    rw [Finset.sum_eq_single m]
    · simp [I.mem_pathTo_self m, leafWeight, hleaf, hC m]
    · intro l _ hne
      rw [if_neg]
      intro hm
      obtain ⟨c, hc, -⟩ := I.exists_child_mem_pathTo hm (Ne.symm hne)
      exact hleaf c hc
    · intro h
      exact absurd (Finset.mem_univ _) h
  · -- branching: regroup the lives through `m` by their child of `m`
    have hchild : ∃ c, I.parent c = some m := by
      by_contra hno
      push_neg at hno
      exact hleaf hno
    unfold lifeWeight
    rw [I.sum_regroup (fun c => I.parent c = some m) (fun l => m ∈ I.pathTo l) _
      (fun l hf => by
        have hl : I.IsLeaf l := by
          by_contra hl
          exact hf (I.leafWeight_eq_zero_of_not_leaf F π C hl)
        have hlm : m ≠ l := by
          rintro rfl
          exact hleaf hl
        exact ⟨fun hm => (I.exists_child_mem_pathTo hm hlm).elim fun c hc => ⟨c, hc.2, hc.1⟩,
          fun ⟨c, hc, hpc⟩ => I.parent_mem_pathTo hpc hc⟩)
      (fun l c c' hc hc' hp hp' => I.eq_of_mem_pathTo hc hc'
        (by rw [I.length_pathTo_of_some hp, I.length_pathTo_of_some hp']))]
    calc _ = ∑ c, π.weight (Centered.worldOf m) * I.flowWeight F m *
          (if I.parent c = some m then F.share c else 0) := by
          refine Finset.sum_congr rfl (fun c _ => ?_)
          by_cases hc : I.parent c = some m
          · rw [if_pos hc, if_pos hc]
            have hdepth : I.depth m < I.depth c := I.depth_lt c m hc
            have hle : I.depth c ≤ D := Finset.le_sup (f := I.depth) (Finset.mem_univ c)
            have := ih (D - I.depth c) (by omega) c rfl
            unfold lifeWeight at this
            rw [this, I.flowWeight_of_some F hc, I.same_world c m hc]
            ring
          · rw [if_neg hc, if_neg hc, mul_zero]
      _ = π.weight (Centered.worldOf m) * I.flowWeight F m := by
          rw [← Finset.mul_sum, hF m hchild, mul_one]

/-- Under a conserving flow, the weight of a moment as a past is its centered weight under
the flow selector. -/
theorem lifeWeight_conserving_eq_jointWeight (hF : I.Conserving F) (hC : ∀ l, C l) (m : M) :
    I.lifeWeight F π C m = jointWeight π (I.flowSelector F) m := by
  rw [I.lifeWeight_conserving F π C hF hC]
  simp [jointWeight, flowSelector]

/--
**Copy flows inflate the past.** Under `copyFlow`, the weight of a moment as a past is its
world's prior times the number of candidate lives that pass through it.
-/
theorem lifeWeight_copy (m : M) :
    I.lifeWeight (copyFlow M) π C m = π.weight (Centered.worldOf m) *
      ((Finset.univ.filter fun l : M => m ∈ I.pathTo l ∧ I.IsLeaf l ∧ C l).card : ℝ) := by
  unfold lifeWeight leafWeight
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  by_cases hm : m ∈ I.pathTo l
  · by_cases hl : I.IsLeaf l ∧ C l
    · simp [hm, hl, I.worldOf_of_mem_pathTo hm]
    · simp [hm, hl]
  · simp [hm]

/--
**Conserving flows preserve world priors.** With a conserving, root-normalized flow and every
subject a candidate, the world marginal of the subjects (the SOA's derived prior) is the
original prior.
-/
theorem worldMass_subjects_conserving (hF : I.Conserving F) (hR : I.RootNormalized F)
    (hC : ∀ l, C l) (w : W) (hw : ∃ m : M, Centered.worldOf m = w) :
    worldMass (I.subjects Mo F π C) w = π.weight w := by
  simp only [worldMass, subjects]
  rw [I.sum_regroup (fun r => I.parent r = none ∧ Centered.worldOf r = w)
      (fun l => Centered.worldOf l = w) _
      (fun l _ => by
        constructor
        · intro hl
          obtain ⟨r, hr, hr0⟩ := I.exists_root_mem_pathTo l
          exact ⟨r, hr, hr0, by rw [I.worldOf_of_mem_pathTo hr, hl]⟩
        · rintro ⟨r, hr, -, hrw⟩
          rw [← I.worldOf_of_mem_pathTo hr, hrw])
      (fun l c c' hc hc' hp hp' => I.eq_of_mem_pathTo hc hc'
        (by rw [I.length_pathTo_of_none hp.1, I.length_pathTo_of_none hp'.1]))]
  obtain ⟨m, hm⟩ := hw
  obtain ⟨r0, hr0, hr00⟩ := I.exists_root_mem_pathTo m
  calc _ = ∑ r, π.weight w *
        (if I.parent r = none ∧ Centered.worldOf r = w then F.share r else 0) := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        by_cases hr : I.parent r = none ∧ Centered.worldOf r = w
        · rw [if_pos hr, if_pos hr]
          have := I.lifeWeight_conserving F π C hF hC r
          unfold lifeWeight at this
          rw [this, I.flowWeight_of_none F hr.1, hr.2]
        · rw [if_neg hr, if_neg hr, mul_zero]
    _ = π.weight w := by
        rw [← Finset.mul_sum, hR w ⟨r0, hr00, by rw [I.worldOf_of_mem_pathTo hr0, hm]⟩, mul_one]

theorem worldMass_subjects_split (hC : ∀ l, C l) (w : W)
    (hw : ∃ m : M, Centered.worldOf m = w) :
    worldMass (I.subjects Mo I.splitFlow π C) w = π.weight w :=
  I.worldMass_subjects_conserving Mo I.splitFlow π C I.splitFlow_conserving
    I.splitFlow_rootNormalized hC w hw

/-- **Copy flows multiply world weights by the number of lives** (SIA's count). -/
theorem worldMass_subjects_copy (w : W) :
    worldMass (I.subjects Mo (copyFlow M) π C) w = π.weight w *
      ((Finset.univ.filter fun l : M => Centered.worldOf l = w ∧ I.IsLeaf l ∧ C l).card : ℝ) := by
  simp only [worldMass, subjects, leafWeight, flowWeight_copy, mul_one]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  by_cases hw : Centered.worldOf l = w
  · by_cases hl : I.IsLeaf l ∧ C l <;> simp [hw, hl]
  · simp [hw]

/-!
## The "now" lemma
-/

/-- "At the moment of my life where I have seen exactly `h`, `B` holds." -/
def NowSat (h : History O) (B : M → Prop) (l : M) : Prop :=
  ∃ m ∈ I.pathTo l, I.streamOf Mo m = h ∧ B m

/-- The moment-level credence: moments whose stream so far is `h`, weighted as pasts. -/
def nowCredence (h : History O) (B : M → Prop) : ℝ :=
  (∑ m, if I.streamOf Mo m = h ∧ B m then I.lifeWeight F π C m else 0) /
    ∑ m, if I.streamOf Mo m = h then I.lifeWeight F π C m else 0

omit [Fintype M] [Fintype W] in
lemma nowSat_prefix {h : History O} {B : M → Prop} {l : M} (hn : I.NowSat Mo h B l) :
    h <+: I.streamOf Mo l := by
  obtain ⟨m, hm, hmh, -⟩ := hn
  exact hmh ▸ I.streamOf_prefix Mo hm

/--
**The "now" lemma.** For a question `B` about the present moment, the SOA credence of the
individuated model (over subjects, "now" = the length of `h`) equals the moment-level
credence with each moment weighted by its `lifeWeight`.
-/
theorem now_lemma {h : History O} (hh : h ≠ []) (B : M → Prop) :
    (I.subjects Mo F π C).credence h (I.NowSat Mo h B) = I.nowCredence Mo F π C h B := by
  have huniq : ∀ (P : M → Prop), (∀ c, P c → I.streamOf Mo c = h) →
      ∀ l c c', c ∈ I.pathTo l → c' ∈ I.pathTo l → P c → P c' → c = c' :=
    fun P hP l c c' hc hc' hp hp' => I.eq_of_mem_pathTo hc hc'
      (by rw [← I.length_streamOf Mo, ← I.length_streamOf Mo, hP c hp, hP c' hp'])
  have hnum : (I.subjects Mo F π C).jointMass h (I.NowSat Mo h B)
      = ∑ m, if I.streamOf Mo m = h ∧ B m then I.lifeWeight F π C m else 0 := by
    unfold StreamSource.jointMass StreamSource.mass
    simp only [StreamSource.restrict, subjects]
    calc _ = ∑ l, (if I.NowSat Mo h B l then I.leafWeight F π C l else 0) := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          by_cases hn : I.NowSat Mo h B l
          · simp [hn, I.nowSat_prefix Mo hn]
          · simp [hn]
      _ = _ := I.sum_regroup (fun m => I.streamOf Mo m = h ∧ B m) (I.NowSat Mo h B) _
          (fun l _ => Iff.rfl) (huniq _ (fun _ hc => hc.1))
  have hden : (I.subjects Mo F π C).mass h
      = ∑ m, if I.streamOf Mo m = h then I.lifeWeight F π C m else 0 := by
    unfold StreamSource.mass
    simp only [subjects]
    exact I.sum_regroup (fun m => I.streamOf Mo m = h) (fun l => h <+: I.streamOf Mo l) _
      (fun l _ => ⟨fun hp => I.exists_mem_streamOf_eq Mo hh hp,
        fun ⟨m, hm, hmh⟩ => hmh ▸ I.streamOf_prefix Mo hm⟩)
      (huniq _ (fun _ hc => hc))
  rw [StreamSource.credence, hnum, hden, nowCredence]

/--
**Present-tense credences do not depend on future branching** (conserving flows). Then the
SOA's credence about the present moment is the ordinary centered posterior over moments,
with the flow as the selector.
-/
theorem now_conserving (hF : I.Conserving F) (hC : ∀ l, C l) {h : History O} (hh : h ≠ [])
    (B : M → Prop) :
    (I.subjects Mo F π C).credence h (I.NowSat Mo h B)
      = centeredPosterior π (I.flowSelector F) (fun m => I.streamOf Mo m = h) B := by
  have hw := I.lifeWeight_conserving_eq_jointWeight F π C hF hC
  have hden : (∑ m, if I.streamOf Mo m = h then I.lifeWeight F π C m else 0)
      = evidenceMass π (I.flowSelector F) (fun m => I.streamOf Mo m = h) := by
    unfold evidenceMass postWeight
    refine Finset.sum_congr rfl (fun m _ => ?_)
    by_cases hm : I.streamOf Mo m = h <;> simp [hm, hw]
  have hnum : (∑ m, if I.streamOf Mo m = h ∧ B m then I.lifeWeight F π C m else 0)
      = ∑ p, if B p then postWeight π (I.flowSelector F) (fun m => I.streamOf Mo m = h) p
          else 0 := by
    refine Finset.sum_congr rfl (fun m _ => ?_)
    unfold postWeight
    by_cases h1 : I.streamOf Mo m = h <;> by_cases h2 : B m <;> simp [h1, h2, hw]
  rw [I.now_lemma Mo F π C hh, nowCredence, hnum, hden]
  unfold centeredPosterior
  dsimp only
  split_ifs with hZ
  · rw [hZ, div_zero]
  · rfl

/-!
## Recovering plain selector models
-/

/-- The trivial individuation: every moment is its own subject (no continuity at all). -/
def trivial (W M : Type) [Centered W M] : Individuation W M where
  parent _ := none
  depth _ := 0
  depth_lt _ _ h := by simp at h
  same_world _ _ h := by simp at h

omit [Fintype M] [Fintype W] in
/-- **Every selector model is a trivially individuated model**: the derived selector of the
trivial individuation, with the selector read as a flow, is that selector. -/
theorem trivial_leafSelector (σ : Selector W M) :
    (trivial W M).leafSelector (Flow.ofSelector σ) (fun _ => True) = σ := by
  apply Selector.ext_locWeight
  funext w m
  have hleaf : (trivial W M).IsLeaf m := fun c h => by simp [trivial] at h
  have hflow : (trivial W M).flowWeight (Flow.ofSelector σ) m
      = σ.locWeight (Centered.worldOf m) m :=
    (trivial W M).flowWeight_of_none _ rfl
  simp only [leafSelector, hleaf, and_true, hflow]
  split_ifs with hw
  · rw [hw]
  · exact (σ.supports_center w m hw).symm

omit [Fintype M] in
theorem trivial_subjects_eq (σ : Selector W M) :
    (trivial W M).subjects Mo (Flow.ofSelector σ) π (fun _ => True)
      = centeredSource π σ ((trivial W M).streamModel Mo) := by
  rw [subjects_eq_centeredSource, trivial_leafSelector]

end Individuation

end
end Anthropics
