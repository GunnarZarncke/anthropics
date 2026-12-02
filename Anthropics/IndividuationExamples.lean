import Anthropics.Individuation
import Anthropics.SleepingBeautyModel

open Classical
open BigOperators

namespace Anthropics
noncomputable section

open StreamSource Individuation

/-!
# Individuation Case Studies

1. **Duplication.** A fair coin. Beauty wakes; on tails she is then duplicated, and the
   copies see rooms `A` and `B`; on heads she sees room `A`. Same prior, same moments,
   same observations, same individuation. Only the flow differs:

   |                          | heads given awake | P(I see room A) | heads given room A |
   |--------------------------|-------------------|-----------------|--------------------|
   | `splitFlow` (SOA)        | `1/2`             | `3/4`           | `2/3`              |
   | `copyFlow` (SIA-style)   | `1/3`             | `2/3`           | `1/2`              |
   | PBR (no flow)            | `1/2`             | no value        | `1/2`              |

   - `split_now`: under `splitFlow`, the present-tense credence is the moment-level
     posterior with the flow as selector (`now_conserving`);
   - `copy_backward_inflation`: under `copyFlow` it is not. The awakening credence is
     `1/3`, while the moment-level flow posterior is `1/2`: the future duplication inflates
     the weight of the shared past;
   - `candidates_matter`: excluding copy `B` from the candidates moves "heads given awake"
     from `1/2` to `2/3` under `splitFlow`.
2. **Forgetful Beauty, with and without the memory cut.** With the cut (the Monday memory
   is erased on tails, so Tuesday starts a new subject), Wednesday gives `2/3`, the
   duplication answer (`cut_eq_branch`). Without the cut she remembers both awakenings,
   and Wednesday reveals the coin (`memory_heads_wednesday = 1`). PBR, assuming its
   evidence is the stream (memories included), gives `1/2` with the cut and `1` without
   (`pbr_individuation_matters`); with momentary evidence, `1/2` either way
   (`pbr_momentary`).
-/

/-!
## Duplication
-/

namespace Duplication

open SleepingBeauty

inductive Moment
| hAwake
| hRoomA
| tAwake
| tRoomA
| tRoomB
deriving DecidableEq, Repr, Fintype

instance : Centered World Moment where
  worldOf
  | .hAwake => .heads
  | .hRoomA => .heads
  | .tAwake => .tails
  | .tRoomA => .tails
  | .tRoomB => .tails

inductive Sig
| awake
| roomA
| roomB
deriving DecidableEq, Repr, Fintype

def model : Model World Moment Sig where
  obs
  | .hAwake => .awake
  | .tAwake => .awake
  | .hRoomA => .roomA
  | .tRoomA => .roomA
  | .tRoomB => .roomB

/-- The awakening continues into the room; on tails into two rooms (fission). -/
def indiv : Individuation World Moment where
  parent
  | .hRoomA => some .hAwake
  | .tRoomA => some .tAwake
  | .tRoomB => some .tAwake
  | _ => none
  depth
  | .hAwake => 0
  | .tAwake => 0
  | _ => 1
  depth_lt m p h := by cases m <;> simp at h <;> subst h <;> simp
  same_world m p h := by cases m <;> simp at h <;> subst h <;> rfl

def all : Moment → Prop := fun _ => True
def notB : Moment → Prop := fun m => m ≠ .tRoomB
def isHeads : Moment → Prop := fun m => Centered.worldOf m = World.heads

private lemma univ_moment :
    (Finset.univ : Finset Moment) = {.hAwake, .hRoomA, .tAwake, .tRoomA, .tRoomB} := by
  ext m
  cases m <;> simp

private lemma univ_world : (Finset.univ : Finset World) = {World.heads, World.tails} := by
  ext w
  cases w <;> simp

@[simp] lemma path_hAwake : indiv.pathTo .hAwake = [.hAwake] := indiv.pathTo_of_none rfl
@[simp] lemma path_tAwake : indiv.pathTo .tAwake = [.tAwake] := indiv.pathTo_of_none rfl
@[simp] lemma path_hRoomA : indiv.pathTo .hRoomA = [.hAwake, .hRoomA] := by
  rw [indiv.pathTo_of_some (p := .hAwake) rfl, path_hAwake]; rfl
@[simp] lemma path_tRoomA : indiv.pathTo .tRoomA = [.tAwake, .tRoomA] := by
  rw [indiv.pathTo_of_some (p := .tAwake) rfl, path_tAwake]; rfl
@[simp] lemma path_tRoomB : indiv.pathTo .tRoomB = [.tAwake, .tRoomB] := by
  rw [indiv.pathTo_of_some (p := .tAwake) rfl, path_tAwake]; rfl

@[simp] lemma stream (m : Moment) : indiv.streamOf model m = match m with
    | .hAwake => [.awake]
    | .tAwake => [.awake]
    | .hRoomA => [.awake, .roomA]
    | .tRoomA => [.awake, .roomA]
    | .tRoomB => [.awake, .roomB] := by
  cases m <;> simp [streamOf, model]

@[simp] lemma leaf_hRoomA : indiv.IsLeaf .hRoomA := by intro c; cases c <;> simp [indiv]
@[simp] lemma leaf_tRoomA : indiv.IsLeaf .tRoomA := by intro c; cases c <;> simp [indiv]
@[simp] lemma leaf_tRoomB : indiv.IsLeaf .tRoomB := by intro c; cases c <;> simp [indiv]
@[simp] lemma not_leaf_hAwake : ¬ indiv.IsLeaf .hAwake := fun h => h .hRoomA rfl
@[simp] lemma not_leaf_tAwake : ¬ indiv.IsLeaf .tAwake := fun h => h .tRoomA rfl

private lemma siblings_eq (m : Moment) : indiv.siblings m = match m with
    | .hAwake => {.hAwake}
    | .tAwake => {.tAwake}
    | .hRoomA => {.hRoomA}
    | .tRoomA => {.tRoomA, .tRoomB}
    | .tRoomB => {.tRoomA, .tRoomB} := by
  cases m <;> ext c <;> cases c <;> simp [siblings, indiv, Centered.worldOf]

@[simp] lemma split_flow (m : Moment) : indiv.flowWeight indiv.splitFlow m = match m with
    | .tRoomA => 1 / 2
    | .tRoomB => 1 / 2
    | _ => 1 := by
  cases m
  · rw [indiv.flowWeight_of_none _ rfl]; simp [splitFlow, siblings_eq]
  · rw [indiv.flowWeight_of_some _ (p := .hAwake) rfl, indiv.flowWeight_of_none _ rfl]
    simp [splitFlow, siblings_eq]
  · rw [indiv.flowWeight_of_none _ rfl]; simp [splitFlow, siblings_eq]
  · rw [indiv.flowWeight_of_some _ (p := .tAwake) rfl, indiv.flowWeight_of_none _ rfl]
    simp [splitFlow, siblings_eq]
  · rw [indiv.flowWeight_of_some _ (p := .tAwake) rfl, indiv.flowWeight_of_none _ rfl]
    simp [splitFlow, siblings_eq]

@[simp] lemma prior_heads : fairPrior.weight .heads = 1 / 2 := rfl
@[simp] lemma prior_tails : fairPrior.weight .tails = 1 / 2 := rfl

/-- The subjects under a flow and candidate set. -/
abbrev src (F : Flow Moment) (C : Moment → Prop) : StreamSource Moment Sig :=
  indiv.subjects model F fairPrior C

/-! ### Split flow (SOA) -/

theorem split_heads_awake : (src indiv.splitFlow all).credence [.awake] isHeads = 1 / 2 := by
  simp [credence, jointMass, mass, restrict, subjects, leafWeight, univ_moment, all, isHeads,
    Centered.worldOf]
  norm_num

theorem split_predicts_roomA :
    (src indiv.splitFlow all).cond [.awake] [.awake, .roomA] = 3 / 4 := by
  simp [StreamSource.cond, mass, subjects, leafWeight, univ_moment, all, Centered.worldOf]
  norm_num

theorem split_heads_roomA :
    (src indiv.splitFlow all).credence [.awake, .roomA] isHeads = 2 / 3 := by
  simp [credence, jointMass, mass, restrict, subjects, leafWeight, univ_moment, all, isHeads,
    Centered.worldOf]
  norm_num

/-! ### Copy flow (SIA-style) -/

theorem copy_heads_awake : (src (copyFlow Moment) all).credence [.awake] isHeads = 1 / 3 := by
  simp [credence, jointMass, mass, restrict, subjects, leafWeight, univ_moment, all, isHeads,
    Centered.worldOf]
  norm_num

theorem copy_predicts_roomA :
    (src (copyFlow Moment) all).cond [.awake] [.awake, .roomA] = 2 / 3 := by
  simp [StreamSource.cond, mass, subjects, leafWeight, univ_moment, all, Centered.worldOf]
  norm_num

theorem copy_heads_roomA :
    (src (copyFlow Moment) all).credence [.awake, .roomA] isHeads = 1 / 2 := by
  simp [credence, jointMass, mass, restrict, subjects, leafWeight, univ_moment, all, isHeads,
    Centered.worldOf]
  norm_num

/-- **Fault line.** Same prior, moments, observations and individuation; different flow,
different answer, and even different predictions about my next observation. -/
theorem flow_faultline :
    (src indiv.splitFlow all).credence [.awake] isHeads
        ≠ (src (copyFlow Moment) all).credence [.awake] isHeads ∧
      (src indiv.splitFlow all).cond [.awake] [.awake, .roomA]
        ≠ (src (copyFlow Moment) all).cond [.awake] [.awake, .roomA] := by
  rw [split_heads_awake, copy_heads_awake, split_predicts_roomA, copy_predicts_roomA]
  norm_num

/-! ### The "now" lemma at work -/

/-- Under the conserving split flow, the present-tense credence is the moment-level posterior
with the flow as selector. -/
theorem split_now :
    (src indiv.splitFlow all).credence [.awake] (indiv.NowSat model [.awake] isHeads)
      = 1 / 2 := by
  rw [now_conserving indiv model indiv.splitFlow fairPrior all indiv.splitFlow_conserving
    (fun _ => True.intro) (by simp) isHeads]
  simp [centeredPosterior, evidenceMass, postWeight, jointWeight, flowSelector, univ_moment,
    isHeads, Centered.worldOf]
  norm_num

/--
**Backward inflation.** Under `copyFlow` the awakening credence (`1/3`) differs from the
moment-level posterior with the flow as selector (`1/2`): the later duplication inflates the
weight of the shared past. `now_conserving` rules this out for conserving flows.
-/
theorem copy_backward_inflation :
    (src (copyFlow Moment) all).credence [.awake] isHeads = 1 / 3 ∧
      centeredPosterior fairPrior (indiv.flowSelector (copyFlow Moment))
        (fun m => indiv.streamOf model m = [.awake]) isHeads = 1 / 2 := by
  refine ⟨copy_heads_awake, ?_⟩
  simp [centeredPosterior, evidenceMass, postWeight, jointWeight, flowSelector, univ_moment,
    isHeads, Centered.worldOf]
  norm_num

/-! ### Candidates -/

theorem candidates_split_heads_awake :
    (src indiv.splitFlow notB).credence [.awake] isHeads = 2 / 3 := by
  simp [credence, jointMass, mass, restrict, subjects, leafWeight, univ_moment, notB, isHeads,
    Centered.worldOf]
  norm_num

/-- **The reference class matters.** Dropping copy `B` from the candidates changes the
answer, with everything else fixed. -/
theorem candidates_matter :
    (src indiv.splitFlow notB).credence [.awake] isHeads
      ≠ (src indiv.splitFlow all).credence [.awake] isHeads := by
  rw [candidates_split_heads_awake, split_heads_awake]
  norm_num

/-! ### PBR -/

lemma worldContent_roomA (w : World) :
    worldContent (fun m : Moment => indiv.streamOf model m = [.awake, .roomA]) w := by
  cases w
  · exact ⟨.hRoomA, rfl, by simp⟩
  · exact ⟨.tRoomA, rfl, by simp⟩

/-- PBR double-halves: a room-`A` moment of *mine* exists in both worlds. -/
theorem pbr_heads_roomA :
    pbrCredence fairPrior (fun m : Moment => indiv.streamOf model m = [.awake, .roomA]) isHeads
      = some (1 / 2) := by
  show pbrCredence fairPrior _ (fun p => Centered.worldOf p = World.heads) = _
  rw [pbrCredence_world]
  simp [-stream, worldPosteriorOnly, worldEvidenceMass, worldPostWeight, worldContent_roomA,
    univ_world]
  norm_num

/-- PBR gives no value to "I will see room `A`": which branch is mine is the first-person
fact. -/
theorem pbr_room_no_value :
    pbrCredence fairPrior
      (fun l => indiv.IsLeaf l ∧ [Sig.awake] <+: indiv.streamOf model l)
      (fun l => indiv.streamOf model l = [.awake, .roomA]) = none := by
  rw [pbrCredence, if_pos]
  exact ⟨.tRoomA, .tRoomB, rfl, by simp [Centered.worldOf], ⟨leaf_tRoomA, by simp⟩,
    ⟨leaf_tRoomB, by simp⟩, by simp, by simp⟩

end Duplication

/-!
## Forgetful Beauty: the memory cut
-/

namespace Forgetful

open SleepingBeauty

inductive Moment
| hMon
| hWed
| tMon
| tTue
| tWed
deriving DecidableEq, Repr, Fintype

instance : Centered World Moment where
  worldOf
  | .hMon => .heads
  | .hWed => .heads
  | .tMon => .tails
  | .tTue => .tails
  | .tWed => .tails

inductive Sig
| awake
| wednesday
deriving DecidableEq, Repr, Fintype

def model : Model World Moment Sig where
  obs
  | .hWed => .wednesday
  | .tWed => .wednesday
  | _ => .awake

/-- The Monday memory is erased on tails: Tuesday starts a new subject. -/
def cut : Individuation World Moment where
  parent
  | .hWed => some .hMon
  | .tWed => some .tTue
  | _ => none
  depth
  | .hWed => 1
  | .tWed => 1
  | _ => 0
  depth_lt m p h := by cases m <;> simp at h <;> subst h <;> simp
  same_world m p h := by cases m <;> simp at h <;> subst h <;> rfl

/-- Beauty remembers: Monday continues into Tuesday. -/
def memory : Individuation World Moment where
  parent
  | .hWed => some .hMon
  | .tTue => some .tMon
  | .tWed => some .tTue
  | _ => none
  depth
  | .hWed => 1
  | .tTue => 1
  | .tWed => 2
  | _ => 0
  depth_lt m p h := by cases m <;> simp at h <;> subst h <;> simp
  same_world m p h := by cases m <;> simp at h <;> subst h <;> rfl

def all : Moment → Prop := fun _ => True
def isHeads : Moment → Prop := fun m => Centered.worldOf m = World.heads

private lemma univ_moment :
    (Finset.univ : Finset Moment) = {.hMon, .hWed, .tMon, .tTue, .tWed} := by
  ext m
  cases m <;> simp

@[simp] lemma prior_heads : fairPrior.weight .heads = 1 / 2 := rfl
@[simp] lemma prior_tails : fairPrior.weight .tails = 1 / 2 := rfl

section Cut

@[simp] lemma cut_stream (m : Moment) : cut.streamOf model m = match m with
    | .hMon => [.awake]
    | .tMon => [.awake]
    | .tTue => [.awake]
    | .hWed => [.awake, .wednesday]
    | .tWed => [.awake, .wednesday] := by
  cases m
  · simp [streamOf, cut.pathTo_of_none (m := .hMon) rfl, model]
  · rw [streamOf, cut.pathTo_of_some (p := .hMon) rfl, cut.pathTo_of_none (m := .hMon) rfl]
    rfl
  · simp [streamOf, cut.pathTo_of_none (m := .tMon) rfl, model]
  · simp [streamOf, cut.pathTo_of_none (m := .tTue) rfl, model]
  · rw [streamOf, cut.pathTo_of_some (p := .tTue) rfl, cut.pathTo_of_none (m := .tTue) rfl]
    rfl

@[simp] lemma cut_leaf (m : Moment) : cut.IsLeaf m ↔ (m = .hWed ∨ m = .tMon ∨ m = .tWed) := by
  constructor
  · intro h
    cases m
    · exact absurd (h .hWed rfl) (by simp)
    · simp
    · simp
    · exact absurd (h .tWed rfl) (by simp)
    · simp
  · rintro (rfl | rfl | rfl) <;> intro c <;> cases c <;> simp [cut]

private lemma cut_siblings (m : Moment) : cut.siblings m = match m with
    | .hMon => {.hMon}
    | .hWed => {.hWed}
    | .tMon => {.tMon, .tTue}
    | .tTue => {.tMon, .tTue}
    | .tWed => {.tWed} := by
  cases m <;> ext c <;> cases c <;> simp [siblings, cut, Centered.worldOf]

@[simp] lemma cut_flow (m : Moment) : cut.flowWeight cut.splitFlow m = match m with
    | .tMon => 1 / 2
    | .tTue => 1 / 2
    | .tWed => 1 / 2
    | _ => 1 := by
  cases m
  · rw [cut.flowWeight_of_none _ rfl]; simp [splitFlow, cut_siblings]
  · rw [cut.flowWeight_of_some _ (p := .hMon) rfl, cut.flowWeight_of_none _ rfl]
    simp [splitFlow, cut_siblings]
  · rw [cut.flowWeight_of_none _ rfl]; simp [splitFlow, cut_siblings]
  · rw [cut.flowWeight_of_none _ rfl]; simp [splitFlow, cut_siblings]
  · rw [cut.flowWeight_of_some _ (p := .tTue) rfl, cut.flowWeight_of_none _ rfl]
    simp [splitFlow, cut_siblings]

/-- With the memory cut, Beauty on Wednesday is a two-thirder (the SOA's forgetful Beauty). -/
theorem cut_heads_wednesday :
    (cut.subjects model cut.splitFlow fairPrior all).credence [.awake, .wednesday] isHeads
      = 2 / 3 := by
  simp [credence, jointMass, mass, restrict, subjects, leafWeight, univ_moment, all, isHeads,
    Centered.worldOf]
  norm_num

/-- **A memory cut acts like a branch.** Forgetful Beauty on Wednesday answers like the
duplicated Beauty in room `A`. -/
theorem cut_eq_branch :
    (cut.subjects model cut.splitFlow fairPrior all).credence [.awake, .wednesday] isHeads
      = (Duplication.src Duplication.indiv.splitFlow Duplication.all).credence
          [.awake, .roomA] Duplication.isHeads := by
  rw [cut_heads_wednesday, Duplication.split_heads_roomA]

end Cut

section Memory

@[simp] lemma memory_stream (m : Moment) : memory.streamOf model m = match m with
    | .hMon => [.awake]
    | .tMon => [.awake]
    | .tTue => [.awake, .awake]
    | .hWed => [.awake, .wednesday]
    | .tWed => [.awake, .awake, .wednesday] := by
  cases m
  · simp [streamOf, memory.pathTo_of_none (m := .hMon) rfl, model]
  · rw [streamOf, memory.pathTo_of_some (p := .hMon) rfl, memory.pathTo_of_none (m := .hMon) rfl]
    rfl
  · simp [streamOf, memory.pathTo_of_none (m := .tMon) rfl, model]
  · rw [streamOf, memory.pathTo_of_some (p := .tMon) rfl, memory.pathTo_of_none (m := .tMon) rfl]
    rfl
  · rw [streamOf, memory.pathTo_of_some (p := .tTue) rfl,
      memory.pathTo_of_some (m := .tTue) (p := .tMon) rfl, memory.pathTo_of_none (m := .tMon) rfl]
    rfl

@[simp] lemma memory_leaf (m : Moment) : memory.IsLeaf m ↔ (m = .hWed ∨ m = .tWed) := by
  constructor
  · intro h
    cases m
    · exact absurd (h .hWed rfl) (by simp)
    · simp
    · exact absurd (h .tTue rfl) (by simp)
    · exact absurd (h .tWed rfl) (by simp)
    · simp
  · rintro (rfl | rfl) <;> intro c <;> cases c <;> simp [memory]

private lemma memory_siblings (m : Moment) : memory.siblings m = {m} := by
  cases m <;> ext c <;> cases c <;> simp [siblings, memory, Centered.worldOf]

lemma memory_flow (m : Moment) : memory.flowWeight memory.splitFlow m = 1 := by
  induction m using memory.induction_parent with
  | root m hm => rw [memory.flowWeight_of_none _ hm]; simp [splitFlow, memory_siblings]
  | step m p hm ih => rw [memory.flowWeight_of_some _ hm, ih]; simp [splitFlow, memory_siblings]

/-- Without the cut, Wednesday's stream reveals the coin. -/
theorem memory_heads_wednesday :
    (memory.subjects model (copyFlow Moment) fairPrior all).credence [.awake, .wednesday]
      isHeads = 1 ∧
    (memory.subjects model memory.splitFlow fairPrior all).credence [.awake, .wednesday]
      isHeads = 1 := by
  constructor
  · simp [credence, jointMass, mass, restrict, subjects, leafWeight, univ_moment, all, isHeads,
      Centered.worldOf]
  · simp [credence, jointMass, mass, restrict, subjects, leafWeight, univ_moment, all, isHeads,
      Centered.worldOf, memory_flow]

end Memory

/-!
### PBR on Wednesday

PBR needs no flow, but it still needs to say what *my evidence* is. We **assume** it is the
moment's whole stream (`streamOf`): what the present perspective contains, memories
included. The PBR source does not state this; it is our reading. With that assumption the
individuation (memory cut or not) changes PBR's answer (`pbr_cut`, `pbr_memory`). With only
the momentary observation as evidence, it would not (`pbr_momentary`).
-/

section PBR

private lemma univ_world : (Finset.univ : Finset World) = {World.heads, World.tails} := by
  ext w; cases w <;> simp

/-- With the cut, a Wednesday moment with stream `[awake, wednesday]` exists in both worlds. -/
lemma cut_worldContent (w : World) :
    worldContent (fun m : Moment => cut.streamOf model m = [.awake, .wednesday]) w := by
  cases w
  · exact ⟨.hWed, rfl, by simp⟩
  · exact ⟨.tWed, rfl, by simp⟩

/-- Without the cut, only the heads world has a moment with stream `[awake, wednesday]`. -/
lemma memory_worldContent (w : World) :
    worldContent (fun m : Moment => memory.streamOf model m = [.awake, .wednesday]) w ↔
      w = .heads := by
  constructor
  · rintro ⟨m, hm, hs⟩
    cases m <;> simp at hs; all_goals (subst hm; rfl)
  · rintro rfl
    exact ⟨.hWed, rfl, by simp⟩

/-- PBR with the memory cut: Wednesday is uninformative, `1/2`. -/
theorem pbr_cut :
    pbrCredence fairPrior (fun m : Moment => cut.streamOf model m = [.awake, .wednesday])
      isHeads = some (1 / 2) := by
  show pbrCredence fairPrior _ (fun p => Centered.worldOf p = World.heads) = _
  rw [pbrCredence_world]
  simp [-cut_stream, worldPosteriorOnly, worldEvidenceMass, worldPostWeight, cut_worldContent,
    univ_world]
  norm_num

/-- PBR without the cut: Wednesday's stream reveals the coin, `1`. -/
theorem pbr_memory :
    pbrCredence fairPrior (fun m : Moment => memory.streamOf model m = [.awake, .wednesday])
      isHeads = some 1 := by
  show pbrCredence fairPrior _ (fun p => Centered.worldOf p = World.heads) = _
  rw [pbrCredence_world]
  simp [-memory_stream, worldPosteriorOnly, worldEvidenceMass, worldPostWeight,
    memory_worldContent, univ_world]

/-- With only the momentary observation as evidence, PBR gives `1/2` under either
individuation: the individuation enters PBR only through the stream-as-evidence assumption. -/
theorem pbr_momentary :
    pbrCredence fairPrior (fun m : Moment => model.obs m = .wednesday) isHeads = some (1 / 2) := by
  show pbrCredence fairPrior _ (fun p => Centered.worldOf p = World.heads) = _
  rw [pbrCredence_world]
  have h : ∀ w : World, worldContent (fun m : Moment => model.obs m = .wednesday) w := by
    intro w; cases w
    · exact ⟨.hWed, rfl, rfl⟩
    · exact ⟨.tWed, rfl, rfl⟩
  simp [worldPosteriorOnly, worldEvidenceMass, worldPostWeight, h, univ_world]
  norm_num

/-- **PBR depends on the individuation.** Same moments, observations and prior; only whether
Tuesday continues Monday differs. -/
theorem pbr_individuation_matters :
    pbrCredence fairPrior (fun m : Moment => cut.streamOf model m = [.awake, .wednesday])
        isHeads ≠
      pbrCredence fairPrior (fun m : Moment => memory.streamOf model m = [.awake, .wednesday])
        isHeads := by
  rw [pbr_cut, pbr_memory]
  norm_num

end PBR

end Forgetful

end
end Anthropics
