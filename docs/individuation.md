# Individuation: what "my stream" commits to

[Back to README](../README.md#what-individuation-is)

Lean: [`Anthropics/Individuation.lean`](../Anthropics/Individuation.lean); case
studies in [`Anthropics/IndividuationExamples.lean`](../Anthropics/IndividuationExamples.lean).

## Why a second abstraction

A `Selector` says how a world's mass is spread over its centered states. It does not
say *what* those states are. In the core Sleeping Beauty model they are
observer-moments (the awakenings). In the SOA they are whole streams (lives). Turning a
world into streams takes choices that the observations do not make:

1. **What one stream is.** In fission, are there two subjects all along whose pasts
   coincide, or one stream that branches?
2. **When a stream ends.** Does memory erasure end a subject?
3. **How weight divides among continuations.** Split, or full weight for each?
4. **Which subjects could be me.** The reference class.

The individuation layer makes each of these a named parameter, the way `Selector` did
for "where am I in this world".

## The objects

- **Moments** `M`: observer-moments, each in one world (`Centered W M`), each with a
  momentary observation (`Model W M O`).
- **`Individuation W M`**: a forest given by `parent : M → Option M` (with a `depth`
  that makes it well-founded, and parents in the same world).
  - No parent: a new subject starts here (e.g. after memory erasure).
  - Several children: fission.
  - A **subject** is a leaf. Its stream (`streamOf`) is the observations along its
    unique path from a root (`pathTo`). Before a fission, subjects share their past
    moments.
  - The past is never ambiguous (`eq_of_mem_pathTo`). Only the future (which branch)
    and the roots (which life) are open.
- **`Flow M`**: `share m` is the weight of `m` relative to its parent (for a root,
  relative to its world). A moment's `flowWeight` is the product of shares along its
  path.
  - `splitFlow`: siblings share equally. It is `Conserving` and `RootNormalized`.
  - `copyFlow`: every continuation keeps full weight (SIA-style).
- **Candidates** `C : M → Prop`, applied to subjects: which lives could be mine.

From these, a selector is **derived**: `leafSelector` (subjects weighted by their flow
weight, candidates only). The SOA stream source of an individuated model, `subjects`,
is a `centeredSource` with that selector (`subjects_eq_centeredSource`), so all SOA,
SSA, SIA and PBR machinery applies. A plain selector model is the special case of the
trivial individuation, where every moment is its own subject
(`trivial_leafSelector`, `trivial_subjects_eq`).

## General results

- **No backward inflation** (`lifeWeight_conserving`): under a conserving flow with
  every subject a candidate, the weight of a moment *as a past* (`lifeWeight`, the
  total weight of the lives through it) equals its own weight. How often its future
  branches does not change it.
- **Copy flows inflate the past** (`lifeWeight_copy`): under `copyFlow`, the weight of
  a past moment is its world's prior times the number of lives through it.
- **World priors** (`worldMass_subjects_split`, `worldMass_subjects_copy`): the split
  flow preserves the world prior as the subjects' world marginal. The copy flow
  multiplies it by the number of lives in the world, which is SIA's count.
- **The "now" lemma** (`now_lemma`): the SOA locates "now" by the length of the
  history; moment-based theories locate it by the moment. For a question about the
  present moment, the SOA credence over subjects equals the moment-level credence with
  each moment weighted by its `lifeWeight`. Under a conserving flow this is the
  ordinary centered posterior over moments with the flow as selector
  (`now_conserving`): present-tense credences do not depend on future branching.

## How the theories fill the parameters

| Theory | Individuation | Flow | Credence works on |
|---|---|---|---|
| SSA / SIA on awakenings (core model) | trivial: every moment its own subject | root shares are the selector | moments |
| SOA | memory continuity; fission branches | `split` (derived from the world model) | subjects (streams) |
| SIA with streams | same | `copy` | subjects |
| PBR | memory continuity, *assumed*: evidence is the stream along my path (see below) | none: no measure over branches or roots | world questions by existence of a state with my evidence (`worldContent`); no value for questions on which states sharing my evidence disagree |
| PPA | trivial or memory | root shares from the parameter/process split | moments |

### PBR's assumption

PBR needs no flow, but it still has to say what *my evidence* is. We assume it is the
moment's whole stream (`streamOf`): what the present perspective contains, memories
included. The PBR post does not say this; it is our reading of it. Under this assumption
the individuation (memory cut or not) changes PBR's answers (`pbr_individuation_matters`
below). With only the momentary observation as evidence, it would not
(`pbr_momentary`). The candidate set would also matter, through the self-locating
test: with fewer states sharing my evidence, fewer questions are refused. This follows
from the definition of `pbrCredence` but is not stated as a theorem.

## Case studies

**Duplication** (fair coin; on tails Beauty is duplicated into rooms A and B). Same
prior, moments, observations and individuation; only the flow differs:

| | heads given awake | P(I see room A) | heads given room A |
|---|---|---|---|
| `splitFlow` (SOA) | 1/2 | 3/4 | 2/3 |
| `copyFlow` (SIA-style) | 1/3 | 2/3 | 1/2 |
| PBR (no flow) | 1/2 | no value | 1/2 |

- `flow_faultline`: the flows disagree even on the prediction of my next observation,
  so the choice of flow is not observationally idle.
- `split_now`: under the split flow, the present-tense credence is the moment-level
  posterior with the flow as selector.
- `copy_backward_inflation`: under the copy flow, the awakening credence is 1/3 while
  the moment-level flow posterior is 1/2. The later duplication inflates the weight of
  the shared past.
- `candidates_matter`: excluding copy B from the candidates moves "heads given awake"
  from 1/2 to 2/3 under the split flow.
- `pbr_heads_roomA`, `pbr_room_no_value`: PBR double-halves, and gives no value to
  "I will see room A".

**Forgetful Beauty, with and without the memory cut.**

- With the cut (Tuesday starts a new subject), Wednesday gives 2/3, the duplication
  answer (`cut_heads_wednesday`, `cut_eq_branch`): a memory cut acts like a branch.
- Without it, she remembers both awakenings and Wednesday reveals the coin
  (`memory_heads_wednesday`).
- PBR, with the stream as evidence: `1/2` with the cut (`pbr_cut`), `1` without
  (`pbr_memory`), so PBR's answer depends on the individuation
  (`pbr_individuation_matters`). With momentary evidence only, `1/2` either way
  (`pbr_momentary`).

## Not covered

- **Fusion.** A forest gives each moment at most one predecessor, so merging (e.g. two
  people's memories combined into one later moment) cannot be represented. Supporting
  it would need a DAG and a sum over paths instead of one leaf per subject. The past
  would then no longer be unique.
- **Chain convergence.** If every world is a single chain, all conserving flows and PBR
  should agree, generalizing `pbr_eq_sia`. This is not yet proven.
- **Repeated fission.** The planned example (split gives `1/2^n`, copy gives counts,
  PBR no value) is not yet formalized in this layer; PBR's version is in
  `PBRExamples.lean`.
