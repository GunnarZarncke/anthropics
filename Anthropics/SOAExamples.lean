import Anthropics.SOA
import Anthropics.PPA
import Anthropics.SleepingBeautyModel

open Classical
open BigOperators

namespace Anthropics
noncomputable section

open StreamSource

/-!
# SOA Case Studies

1. **Incubator Sleeping Beauty vs. the Sailor's Child** (§1.6 to §1.9). The two problems
   share one centered model: the same worlds `Coin × Slot`, the same six agents, the same
   uniform prior. The post calls them "formally isomorphic". The SOA still answers
   differently:
   - Beauty, room after validation: anthropic uncertainty, halfer `1/2` (= SSA);
   - Beauty, room before validation: post-anthropic uncertainty, still `1/2` (= SSA);
   - Sailor's Child: no anthropic uncertainty, thirder `1/3` (= SIA).
   The difference sits in the validated stream model. In Beauty the slot variable
   locates *her* (it changes her stream even given tails). In the child's model `φ_A` it
   is the order of the father's port visits, which given tails does not change the child's
   stream (`beauty_slot_indexical` vs. `sailor_slot_irrelevant_given_tails`).

2. **Duplication and forgetful Sleeping Beauty** (§2.2, §2.3), built on the existing
   `SleepingBeauty` worlds, perspectives, `fairPrior` and `halferSelector`. Both are
   halfer during the experiment. Afterwards (Wednesday), forgetful Beauty is a
   *two-thirder*: the `(T, Mon)` stream ends, i.e. memory loss is treated as the death of
   that stream. This equals the duplication answer for the surviving copy
   (`forgetful_after_eq_duplication`), and the overall update stays consistent
   (`forgetful_conservation`).

3. **Copies** (`copies_not_identified`): every split of one world's mass between two copies
   with the same stream is validated exactly by the same `L`, and each gives a different
   credence in "I am `l`". Observations do not identify the selector.

4. **Deriving a selector** (`derivation_summary`): two Sleeping Beauty world models, given
   without any prior or selector, both derive the `halferSelector`, are validated together,
   and answer `1/2` and `1/3`. The difference is in the derived world prior.
-/

namespace TwoSlot

inductive Coin
| heads
| tails
deriving DecidableEq, Repr, Fintype

/-- Beauty: her room. Sailor's Child: which port the father reaches first. -/
inductive Slot
| a
| b
deriving DecidableEq, Repr, Fintype

/-- Worlds `(coin, slot)`, uniform prior. -/
abbrev World := Coin × Slot

/--
Agents. `hA` lives in `(heads, a)`. `tA_a, tA_b` are the two agents of `(tails, a)`, and
`tB_a, tB_b` the two agents of `(tails, b)`. The suffix is the agent's own slot: Beauty's
room, or the child's city (Amsterdam `a`, Boston `b`).
-/
inductive Agent
| hA | hB | tA_a | tA_b | tB_a | tB_b
deriving DecidableEq, Repr, Fintype

instance : Centered World Agent where
  worldOf
  | .hA => (.heads, .a)
  | .hB => (.heads, .b)
  | .tA_a | .tA_b => (.tails, .a)
  | .tB_a | .tB_b => (.tails, .b)

def slotOf : Agent → Slot
| .hA | .tA_a | .tB_a => .a
| .hB | .tA_b | .tB_b => .b

/-- Observations: the validating experience of the setup, and the agent's own slot. -/
inductive Obs
| setup
| here (s : Slot)
deriving DecidableEq, Repr

lemma univ_coin : (Finset.univ : Finset Coin) = {.heads, .tails} := by
  ext c; cases c <;> simp

lemma univ_slot : (Finset.univ : Finset Slot) = {.a, .b} := by
  ext s; cases s <;> simp

@[simp] lemma card_coin : Fintype.card Coin = 2 := rfl

@[simp] lemma card_slot : Fintype.card Slot = 2 := rfl

lemma univ_agent :
    (Finset.univ : Finset Agent) = {.hA, .hB, .tA_a, .tA_b, .tB_a, .tB_b} := by
  ext p; cases p <;> simp

def prior : WorldPrior World where
  weight _ := 1 / 4
  nonneg _ := by norm_num
  nonzero_total :=
    Finset.sum_pos (fun _ _ => by norm_num) ⟨(.heads, .a), Finset.mem_univ _⟩

lemma observerCount_eq (w : World) :
    observerCount Agent w = if w.1 = .heads then 1 else 2 := by
  unfold observerCount
  rw [univ_agent]
  rcases w with ⟨c, s⟩
  cases c <;> cases s <;>
    simp [Finset.filter_insert, Finset.filter_singleton, Centered.worldOf]

def isHeads : World → Prop := fun w => w.1 = .heads

def isHeadsC : Evidence Agent := fun p => isHeads (Centered.worldOf p)

/-!
### The validated stream models

Generators are the model's internal variables `(coin, slot)`, each with weight `1/4`.
-/

/-- Beauty (§1.6): validation first, then she sees her room. -/
def beautyφ : StreamSource World Obs where
  weight _ := 1 / 4
  nonneg _ := by norm_num
  out x := [.setup, .here x.2]

/-- Beauty with early room information (§1.8): she sees her room, then validation. -/
def beautyEarlyφ : StreamSource World Obs where
  weight _ := 1 / 4
  nonneg _ := by norm_num
  out x := [.here x.2, .setup]

/--
The Amsterdam child's model `φ_A` (§1.7). Heads with Boston first means no Amsterdam
child, so that generator produces no stream. In every other case the stream is the
Amsterdam child's own.
-/
def sailorφ : StreamSource World Obs where
  weight _ := 1 / 4
  nonneg _ := by norm_num
  out x := match x with
    | (.heads, .b) => []
    | _ => [.here .a, .setup]

/-- In Beauty's model the slot is indexical: given tails, it decides *who she is*. -/
theorem beauty_slot_indexical : beautyφ.out (.tails, .a) ≠ beautyφ.out (.tails, .b) := by
  simp [beautyφ]

/-- In the child's model the slot is only port order, irrelevant to the child given tails. -/
theorem sailor_slot_irrelevant_given_tails :
    sailorφ.out (.tails, .a) = sailorφ.out (.tails, .b) := rfl

theorem beauty_heads_before_room : beautyφ.credence [.setup] isHeads = 1 / 2 := by
  simp [credence, jointMass, mass, restrict, beautyφ, isHeads, Fintype.sum_prod_type,
    univ_coin, univ_slot]
  norm_num

/-- **Halfer** (§1.6.1): seeing her room does not move Beauty off `1/2`. -/
theorem beauty_heads_after_room : beautyφ.credence [.setup, .here .a] isHeads = 1 / 2 := by
  simp [credence, jointMass, mass, restrict, beautyφ, isHeads, Fintype.sum_prod_type,
    univ_coin, univ_slot]
  norm_num

/-- **Halfer** (§1.8): the order of information does not matter. -/
theorem beautyEarly_heads : beautyEarlyφ.credence [.here .a, .setup] isHeads = 1 / 2 := by
  simp [credence, jointMass, mass, restrict, beautyEarlyφ, isHeads, Fintype.sum_prod_type,
    univ_coin, univ_slot]
  norm_num

/-- **Thirder** (§1.7.1): existence rules out `(H, B)`, leaving three equiprobable pairs. -/
theorem sailor_heads : sailorφ.credence [.here .a, .setup] isHeads = 1 / 3 := by
  simp [credence, jointMass, mass, restrict, sailorφ, isHeads, Fintype.sum_prod_type,
    univ_coin, univ_slot]
  norm_num

theorem sailor_amsterdam_first :
    sailorφ.credence [.here .a, .setup] (fun w => w.2 = .a) = 2 / 3 := by
  simp [credence, jointMass, mass, restrict, sailorφ, Fintype.sum_prod_type,
    univ_coin, univ_slot]
  norm_num

/--
**The new seeming paradox.** Same internal variables, same prior, same history, and the
two problems are formally isomorphic as centered models. Still Beauty is a halfer and
the Sailor's Child a thirder.
-/
theorem beauty_vs_sailor :
    beautyEarlyφ.credence [.here .a, .setup] isHeads
      ≠ sailorφ.credence [.here .a, .setup] isHeads := by
  rw [beautyEarly_heads, sailor_heads]
  norm_num

/-!
### The shared centered model

One `Model World Agent (History Obs)` per observation order. Both problems use the same
worlds, agents, prior and observation map. Only the selector differs.
-/

/-- The agent sees the setup, then their own slot. -/
def slotLastModel : Model World Agent (History Obs) where
  obs p := [.setup, .here (slotOf p)]

/-- The agent sees their own slot, then the setup. -/
def slotFirstModel : Model World Agent (History Obs) where
  obs p := [.here (slotOf p), .setup]

theorem beauty_eq_ssa :
    centeredPosterior prior ssaSelector (extendsHistory slotLastModel [.setup, .here .a])
      isHeadsC = 1 / 2 := by
  simp [centeredPosterior, evidenceMass, postWeight, jointWeight_ssa, univ_agent,
    observerCount_eq, extendsHistory, slotLastModel, isHeadsC, isHeads, prior, slotOf,
    Centered.worldOf]
  norm_num

theorem beautyEarly_eq_ssa :
    centeredPosterior prior ssaSelector (extendsHistory slotFirstModel [.here .a, .setup])
      isHeadsC = 1 / 2 := by
  simp [centeredPosterior, evidenceMass, postWeight, jointWeight_ssa, univ_agent,
    observerCount_eq, extendsHistory, slotFirstModel, isHeadsC, isHeads, prior, slotOf,
    Centered.worldOf]
  norm_num

theorem sailor_eq_sia :
    centeredPosterior prior siaSelector (extendsHistory slotFirstModel [.here .a, .setup])
      isHeadsC = 1 / 3 := by
  simp [centeredPosterior, evidenceMass, postWeight, jointWeight_sia, univ_agent,
    extendsHistory, slotFirstModel, isHeadsC, isHeads, prior, slotOf, Centered.worldOf]
  norm_num

/-- "SSA in anthropic situations, SIA otherwise", on one and the same centered model. -/
theorem soa_matches_ssa_and_sia :
    beautyEarlyφ.credence [.here .a, .setup] isHeads
        = centeredPosterior prior ssaSelector
            (extendsHistory slotFirstModel [.here .a, .setup]) isHeadsC ∧
    sailorφ.credence [.here .a, .setup] isHeads
        = centeredPosterior prior siaSelector
            (extendsHistory slotFirstModel [.here .a, .setup]) isHeadsC := by
  rw [beautyEarly_heads, sailor_heads, beautyEarly_eq_ssa, sailor_eq_sia]
  exact ⟨rfl, rfl⟩

/-!
### Anthropic, post-anthropic, and neither
-/

/-- Beauty's validated centered model. -/
def beautyCentered : StreamSource Agent Obs := centeredSource prior ssaSelector slotLastModel

/-- Beauty-with-early-room's centered model. -/
def beautyEarlyCentered : StreamSource Agent Obs :=
  centeredSource prior ssaSelector slotFirstModel

/-- The Sailor's Child's centered model. -/
def sailorCentered : StreamSource Agent Obs := centeredSource prior siaSelector slotFirstModel

lemma ssa_weight_pos (M : Model World Agent (History Obs)) (p : Agent) :
    0 < (centeredSource prior ssaSelector M).weight p := by
  show 0 < jointWeight prior ssaSelector p
  rw [jointWeight_ssa]
  exact mul_pos (by norm_num [prior])
    (inv_pos.mpr (by exact_mod_cast observerCount_worldOf_pos (W := World) p))

lemma sia_weight_pos (M : Model World Agent (History Obs)) (p : Agent) :
    0 < (centeredSource prior siaSelector M).weight p := by
  show 0 < jointWeight prior siaSelector p
  rw [jointWeight_sia]
  norm_num [prior]

/--
**Anthropic uncertainty situation** (§1.6), with validation idealized (`validates_refl`):
after validation but before seeing her room, Beauty does not know which tails-agent she is.
-/
theorem beauty_anthropic_before_room :
    AnthropicSituation World beautyCentered beautyCentered [.setup] 0 :=
  ⟨validates_refl _ _, .tA_a, .tA_b, by decide, rfl,
    by simp [beautyCentered, centeredSource, slotLastModel],
    by simp [beautyCentered, centeredSource, slotLastModel],
    ssa_weight_pos _ _, ssa_weight_pos _ _⟩

/-- Seeing the room resolves the anthropic uncertainty (it becomes post-anthropic). -/
theorem beauty_not_anthropic_after_room :
    ¬ AnthropicallyUncertain World beautyCentered [.setup, .here .a] := by
  rintro ⟨p, q, hne, hw, hp, hq, -, -⟩
  cases p <;> cases q <;>
    simp_all [beautyCentered, centeredSource, slotLastModel, slotOf, Centered.worldOf]

/-- The Sailor's Child never has anthropic uncertainty once they have their own history. -/
theorem sailor_not_anthropic :
    ¬ AnthropicallyUncertain World sailorCentered [.here .a, .setup] := by
  rintro ⟨p, q, hne, hw, hp, hq, -, -⟩
  cases p <;> cases q <;>
    simp_all [sailorCentered, centeredSource, slotFirstModel, slotOf, Centered.worldOf]

/--
The two children share only the null history (the divergence point of Figure 2), where no
world model has been validated yet.
-/
theorem sailor_converge_at_null : AnthropicallyUncertain World sailorCentered [] :=
  ⟨.tA_a, .tA_b, by decide, rfl, List.nil_prefix, List.nil_prefix,
    sia_weight_pos _ _, sia_weight_pos _ _⟩

def swapSlot : Slot → Slot
| .a => .b
| .b => .a

def swapObs : Obs → Obs
| .setup => .setup
| .here s => .here (swapSlot s)

private lemma restrict_validates (s : Slot) :
    Validates beautyEarlyCentered
      (beautyEarlyCentered.restrict (fun p => slotOf p = s)) [.here s, .setup] 0 := by
  refine validates_zero_iff.mpr (fun h' hp => ?_)
  refine (cond_eq_of_agree_on_consistent beautyEarlyCentered
    (beautyEarlyCentered.restrict (fun p => slotOf p = s)) one_ne_zero rfl
    (fun p hpre => ?_) hp).symm
  cases s <;> cases p <;>
    simp_all [restrict, beautyEarlyCentered, centeredSource, slotFirstModel, slotOf]

/--
**Post-anthropic uncertainty situation** (§1.8). The room is seen before validation, so
Beauty is never anthropically uncertain within a validated model. Still:
1. `[A, setup]` validates `φ_{room = A}`;
2. `[B, setup]` validates `φ_{room = B}`;
3. the room variable separates the two agents of a tails world;
4. the histories are related by swapping one symbol, assumed simple in `L`.
-/
theorem beautyEarly_postAnthropic (Simple : (History Obs → History Obs) → Prop)
    (hsimple : Simple (List.map swapObs)) :
    PostAnthropicSituation World beautyEarlyCentered beautyEarlyCentered slotOf .a .b
      [.here .a, .setup] [.here .b, .setup] 0 Simple :=
  ⟨restrict_validates .a, restrict_validates .b,
    ⟨.tA_a, .tA_b, rfl, rfl, rfl, ssa_weight_pos _ _, ssa_weight_pos _ _⟩,
    List.map swapObs, hsimple, rfl⟩

end TwoSlot

/-!
## Duplication and forgetful Sleeping Beauty
-/

namespace ForgetfulBeauty

open SleepingBeauty

/-- Signals in the stream. -/
inductive Signal
| awake
| wednesday
| roomA
| roomB
deriving DecidableEq, Repr

private lemma univ_perspective :
    (Finset.univ : Finset Perspective) = {Perspective.HM, Perspective.TM, Perspective.TT} := by
  ext p
  cases p <;> simp

/--
Forgetful Beauty (§2.3): the Monday memory is erased on tails, so the `TM` stream ends
(`[awake]`). `HM` and `TT` continue to Wednesday.
-/
def forgetfulModel : Model World Perspective (History Signal) where
  obs
  | .HM => [.awake, .wednesday]
  | .TM => [.awake]
  | .TT => [.awake, .wednesday]

/--
Duplication (§2.2): on heads one Beauty in room A, on tails copies in rooms A and B.
The perspectives are relabeled: `HM` is the heads copy, `TM` the tails copy in A, and
`TT` the tails copy in B.
-/
def duplicationModel : Model World Perspective (History Signal) where
  obs
  | .HM => [.awake, .roomA]
  | .TM => [.awake, .roomA]
  | .TT => [.awake, .roomB]

/-- The validated model: fair coin, then a fair split between the two tails streams. -/
def forgetfulφ : StreamSource Perspective Signal :=
  centeredSource fairPrior halferSelector forgetfulModel

def duplicationφ : StreamSource Perspective Signal :=
  centeredSource fairPrior halferSelector duplicationModel

def heads : Evidence Perspective := fun p => Centered.worldOf p = World.heads

@[simp] lemma jw_HM : jointWeight fairPrior halferSelector .HM = 1 / 2 := by
  simp [jointWeight, halferSelector, halferLocWeight, fairPrior, Centered.worldOf]

@[simp] lemma jw_TM : jointWeight fairPrior halferSelector .TM = 1 / 4 := by
  simp [jointWeight, halferSelector, halferLocWeight, fairPrior, Centered.worldOf]
  norm_num

@[simp] lemma jw_TT : jointWeight fairPrior halferSelector .TT = 1 / 4 := by
  simp [jointWeight, halferSelector, halferLocWeight, fairPrior, Centered.worldOf]
  norm_num

/-- Halfer during the experiment. -/
theorem forgetful_heads_during : forgetfulφ.credence [.awake] heads = 1 / 2 := by
  simp [forgetfulφ, credence, jointMass, mass, restrict, univ_perspective,
    centeredSource, forgetfulModel, heads, Centered.worldOf]
  norm_num

/-- A quarter of the mass is the `(T, Mon)` stream, which ends at the memory erasure. -/
theorem forgetful_stream_ends : forgetfulφ.stopProb [.awake] = 1 / 4 := by
  simp [forgetfulφ, stopProb, stopMass, mass, univ_perspective, centeredSource,
    forgetfulModel]
  norm_num

/-- **Two-thirder after the experiment.** -/
theorem forgetful_heads_after : forgetfulφ.credence [.awake, .wednesday] heads = 2 / 3 := by
  simp [forgetfulφ, credence, jointMass, mass, restrict, univ_perspective,
    centeredSource, forgetfulModel, heads, Centered.worldOf]
  norm_num

theorem forgetful_cond_wednesday : forgetfulφ.cond [.awake] [.awake, .wednesday] = 3 / 4 := by
  simp [forgetfulφ, StreamSource.cond, mass, univ_perspective, centeredSource, forgetfulModel]
  norm_num

theorem forgetful_stopCredence : forgetfulφ.stopCredence [.awake] heads = 0 := by
  simp [forgetfulφ, stopCredence, stopJointMass, stopMass, restrict,
    univ_perspective, centeredSource, forgetfulModel, heads, Centered.worldOf]

/--
**No inconsistency.** The drift from `1/2` to `2/3` is not predictable: it is balanced by the
`1/4` chance that the stream ends (with `0` credence in heads).
-/
theorem forgetful_conservation :
    forgetfulφ.credence [.awake] heads
      = forgetfulφ.cond [.awake] [.awake, .wednesday]
          * forgetfulφ.credence [.awake, .wednesday] heads
        + forgetfulφ.stopProb [.awake] * forgetfulφ.stopCredence [.awake] heads := by
  rw [forgetful_heads_during, forgetful_cond_wednesday, forgetful_heads_after,
    forgetful_stream_ends, forgetful_stopCredence]
  norm_num

theorem duplication_heads_monday : duplicationφ.credence [.awake] heads = 1 / 2 := by
  simp [duplicationφ, credence, jointMass, mass, restrict, univ_perspective,
    centeredSource, duplicationModel, heads, Centered.worldOf]
  norm_num

theorem duplication_heads_given_roomA :
    duplicationφ.credence [.awake, .roomA] heads = 2 / 3 := by
  simp [duplicationφ, credence, jointMass, mass, restrict, univ_perspective,
    centeredSource, duplicationModel, heads, Centered.worldOf]
  norm_num

/--
"SOA treats forgetful Sleeping Beauty exactly as Duplicate Sleeping Beauty, with one of the
duplicates being subsequently eliminated."
-/
theorem forgetful_after_eq_duplication :
    forgetfulφ.credence [.awake, .wednesday] heads
      = duplicationφ.credence [.awake, .roomA] heads := by
  rw [forgetful_heads_after, duplication_heads_given_roomA]

end ForgetfulBeauty

/-!
## Observations do not identify the selector

One world, two copies `l` and `r` with the same stream. Any split `t : 1 - t` of the
world's mass gives the same stream marginal, so every such model is validated exactly by the
same `L`. Yet "I am `l`" has credence `t`. This is the stream-side counterpart of PBR's
`selfLocating_selector_arbitrary`.
-/

namespace Copies

inductive Copy
| l
| r
deriving DecidableEq, Repr, Fintype

instance : Centered Unit Copy := ⟨fun _ => ()⟩

def prior : WorldPrior Unit where
  weight _ := 1
  nonneg _ := zero_le_one
  nonzero_total := by simp

/-- Split the world's mass `t : 1 - t` between the copies. -/
def split (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Selector Unit Copy where
  locWeight _ c := match c with
    | .l => t
    | .r => 1 - t
  nonneg _ c := by cases c <;> simp [ht0, ht1]
  supports_center _ _ h := absurd rfl h

/-- Both copies see the same stream. -/
def model : Model Unit Copy (History Unit) where
  obs _ := [()]

def src (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : StreamSource Copy Unit :=
  centeredSource prior (split t ht0 ht1) model

def isL : Copy → Prop := fun c => c = .l

private lemma univ_copy : (Finset.univ : Finset Copy) = {.l, .r} := by
  ext c
  cases c <;> simp

variable {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)

lemma src_stopMass (s : History Unit) :
    (src t ht0 ht1).stopMass s = if s = [()] then 1 else 0 := by
  by_cases hs : s = [()]
  · subst hs
    simp [src, stopMass, centeredSource, model, jointWeight, prior, split, univ_copy]
  · have hs' : ¬ [()] = s := fun h => hs h.symm
    simp [src, stopMass, centeredSource, model, hs, hs']

/-- Every split is validated by exactly the same `L`s. -/
theorem copies_validated_together {Q : Type} [Fintype Q] (L : StreamSource Q Unit)
    {t' : ℝ} (ht0' : 0 ≤ t') (ht1' : t' ≤ 1) (h : History Unit) (ε : ℝ) :
    Validates L (src t ht0 ht1) h ε ↔ Validates L (src t' ht0' ht1') h ε :=
  validates_iff_of_stopMass_eq (fun s => by rw [src_stopMass, src_stopMass])

theorem copies_credence : (src t ht0 ht1).credence [()] isL = t := by
  simp [credence, jointMass, mass, restrict, src, centeredSource, model, jointWeight, prior,
    split, univ_copy, isL]

/--
**The selector is not identified by observations.** For every `t ∈ [0, 1]`, the model with
split `t` is validated exactly by the symmetric model, and gives "I am `l`" credence `t`.
-/
theorem copies_not_identified :
    Validates (src (1 / 2) (by norm_num) (by norm_num)) (src t ht0 ht1) [()] 0 ∧
      (src t ht0 ht1).credence [()] isL = t :=
  ⟨(copies_validated_together (by norm_num) (by norm_num) _ ht0 ht1 _ _).mp
      (validates_refl _ _),
    copies_credence ht0 ht1⟩

end Copies

/-!
## Deriving a selector from a world model

Two generative stories for Sleeping Beauty, written directly as world models over the
awakenings `HM, TM, TT`, with no prior or selector given:

- `coinφ`: "a fair coin; on tails, Monday or Tuesday with equal chance" (`1/2, 1/4, 1/4`);
- `awakeningφ`: "each awakening is equally likely to be this one" (`1/3` each).

`derivedSelector` reads the selector off each model. Both derive the *same* selector, the
existing `halferSelector` (`coin_selector`, `awakening_selector`). They differ in the
derived world prior instead: `1/2` vs `1/3` on heads. So in this factorization the
SIA-vs-SSA difference sits in the world marginal, not in the shares.

Both stories also produce the same stream marginal, so the observations validate both
together (`stories_validated_together`). They still answer `1/2` and `1/3`. Deriving
the selector from a model is mechanical; choosing the model is not.
-/

namespace Derivation

open SleepingBeauty

def coinφ : StreamSource Perspective Obs where
  weight
    | .HM => 1 / 2
    | .TM => 1 / 4
    | .TT => 1 / 4
  nonneg p := by cases p <;> norm_num
  out _ := [.awake_no_day]

def awakeningφ : StreamSource Perspective Obs where
  weight _ := 1 / 3
  nonneg _ := by norm_num
  out _ := [.awake_no_day]

private lemma univ_perspective :
    (Finset.univ : Finset Perspective) = {Perspective.HM, Perspective.TM, Perspective.TT} := by
  ext p
  cases p <;> simp

lemma coin_pos : 0 < ∑ p, coinφ.weight p := by
  simp [coinφ, univ_perspective]
  norm_num

lemma awakening_pos : 0 < ∑ p, awakeningφ.weight p := by
  simp [awakeningφ, univ_perspective]

theorem coin_prior :
    (derivedPrior (W := World) coinφ coin_pos).weight .heads = 1 / 2 ∧
      (derivedPrior (W := World) coinφ coin_pos).weight .tails = 1 / 2 := by
  simp [derivedPrior, worldMass, coinφ, univ_perspective, Centered.worldOf]
  norm_num

theorem awakening_prior :
    (derivedPrior (W := World) awakeningφ awakening_pos).weight .heads = 1 / 3 ∧
      (derivedPrior (W := World) awakeningφ awakening_pos).weight .tails = 2 / 3 := by
  simp [derivedPrior, worldMass, awakeningφ, univ_perspective, Centered.worldOf]
  norm_num

/-- The coin story derives the halfer selector. -/
theorem coin_selector :
    (derivedSelector (W := World) coinφ).locWeight = halferSelector.locWeight := by
  funext w p
  cases w <;> cases p <;>
    simp [derivedSelector, worldMass, coinφ, univ_perspective, halferSelector,
      halferLocWeight, Centered.worldOf] <;> norm_num

/-- So does the awakening story. -/
theorem awakening_selector :
    (derivedSelector (W := World) awakeningφ).locWeight = halferSelector.locWeight := by
  funext w p
  cases w <;> cases p <;>
    simp [derivedSelector, worldMass, awakeningφ, univ_perspective, halferSelector,
      halferLocWeight, Centered.worldOf] <;> norm_num

def heads : Evidence Perspective := fun p => Centered.worldOf p = World.heads

theorem coin_heads : coinφ.credence [.awake_no_day] heads = 1 / 2 := by
  simp [credence, jointMass, mass, restrict, coinφ, univ_perspective, heads, Centered.worldOf]
  norm_num

theorem awakening_heads : awakeningφ.credence [.awake_no_day] heads = 1 / 3 := by
  simp [credence, jointMass, mass, restrict, awakeningφ, univ_perspective, heads,
    Centered.worldOf]

/-- The two stories have the same stream marginal: one stream, total weight `1`. -/
theorem stories_validated_together {Q : Type} [Fintype Q] (L : StreamSource Q Obs)
    (h : History Obs) (ε : ℝ) :
    Validates L coinφ h ε ↔ Validates L awakeningφ h ε := by
  refine validates_iff_of_stopMass_eq (fun s => ?_)
  by_cases hs : [Obs.awake_no_day] = s
  · subst hs
    simp [stopMass, coinφ, awakeningφ, univ_perspective]
    norm_num
  · simp [stopMass, coinφ, awakeningφ, hs]

/-- **Summary.** Same selector, same observations, different world model, different answer. -/
theorem derivation_summary :
    (derivedSelector (W := World) coinφ).locWeight
        = (derivedSelector (W := World) awakeningφ).locWeight ∧
      Validates coinφ awakeningφ [.awake_no_day] 0 ∧
      coinφ.credence [.awake_no_day] heads = 1 / 2 ∧
      awakeningφ.credence [.awake_no_day] heads = 1 / 3 :=
  ⟨coin_selector.trans awakening_selector.symm,
    (stories_validated_together coinφ _ _).mp (validates_refl _ _),
    coin_heads, awakening_heads⟩

end Derivation

end
end Anthropics
