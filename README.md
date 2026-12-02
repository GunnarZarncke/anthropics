# Anthropics (Lean Formalization)

This repository is a Lean 4 formalization of anthropic reasoning, centered on the
Sleeping Beauty problem and its nearby distinctions.

The project is written so that:
- generic anthropic machinery lives in `Anthropics/Core.lean`,
- Sleeping Beauty-specific modeling lives in `Anthropics/SleepingBeautyModel.lean`,
- decision-theoretic and world-only extensions live in `Anthropics/SleepingBeauty.lean`,
- each further theory of anthropics gets a general module plus an examples module:
  - `PPA` / `PPAExamples`: Parametric Process Assumption, also home of the SIA and
    SSA selectors;
  - `SOA` / `SOAExamples`: Stream of Observations Assumption;
  - `PBR` / `PBRExamples`: Perspective-Based Reasoning.

## What this formalization is for

Many anthropic disputes use the same words but mix different objects:
- world-level credence (`P(world | world evidence)`),
- centered credence (`P(world | centered evidence, selector)`),
- betting fairness under one-shot vs repeated offers.

This code separates those objects explicitly. The same prior and the same coarse
observation can produce different posteriors once a different selector is chosen.

## What a selector is (and why it is introduced)

A `Selector` is the rule that allocates world-level mass to centered states
(perspectives) inside each world.

- `WorldPrior` tells you how much mass each world gets.
- `Selector` tells you how that mass is distributed over perspectives in that world.

It is introduced because centered conditioning is otherwise incomplete:
world priors plus centered evidence do not, by themselves, determine a unique
posterior over worlds.

In this framework, the selector is explicitly **underdetermined** by the base
empirical setup. Different selectors can be compatible with the same prior and
observations, yet imply different centered posteriors.

So the selector is treated as a deliberate modeling **artifact**:
- not "fake," but an added theoretical convention;
- required to complete a centered-update rule;
- the location where anthropic principles are encoded.

This is exactly what the fault-line theorem shows:
same prior + same evidence + different selector can yield different posteriors.

The SOA is different: it does not choose a selector separately. It derives the
selector from the world model it adopts. See
[SOA: how it relates to selectors](docs/positions/soa.md#how-the-soa-relates-to-selectors).

## Reading map (for non-Lean readers)

If you do not know Lean, read in this order:

1. `Anthropics/Core.lean`
   - defines the vocabulary:
     - worlds `W`, perspectives `P`, observations `O`
     - `Centered`, `Model`, `WorldPrior`, `Selector`
     - `worldPosterior` and `worldPosteriorNZ`
2. `Anthropics/SleepingBeautyModel.lean`
   - instantiates that vocabulary for Sleeping Beauty
   - defines the two centered selectors and proves the main posterior theorems
3. `Anthropics/SleepingBeauty.lean`
   - adds world-only conditioning and betting semantics
   - shows why 1/3 vs 1/2 can both appear, depending on what is being evaluated
4. `Anthropics/PPA.lean`
   - defines `observerCount` and the general `siaSelector` / `ssaSelector`, used by
     the later modules for comparison
   - then the PPA selector itself
5. `Anthropics/SOA.lean`, `Anthropics/PBR.lean`
   - two theories that replace the selector rather than choosing one: the SOA
     derives it from a validated stream model, and PBR refuses one for
     self-locating questions
6. The `*Examples.lean` files
   - worked cases (Sleeping Beauty variants, Incubator, Sailor's Child, Fission,
     Finite Basic Model, ...) with exact numbers

## Theory positions modeled explicitly

Each position has its own page in `docs/positions/`, with the Lean objects, the
general results and the case studies:

| Position | Page | Lean | Sleeping Beauty, heads given awake |
|---|---|---|---|
| Centered Awakening-Count (Thirder-like, SIA) | [thirder.md](docs/positions/thirder.md) | `thirderSelector`, `siaSelector` | 1/3 |
| Centered Split-World-Mass (Halfer-like, SSA) | [split-world-mass.md](docs/positions/split-world-mass.md) | `halferSelector`, `ssaSelector` | 1/2 |
| World-only updating (selector-free) | [world-only.md](docs/positions/world-only.md) | `worldPosteriorOnly` | 1/2 |
| Parametric Process Assumption (PPA) | [ppa.md](docs/positions/ppa.md) | `PPA.lean`, `PPAExamples.lean` | 1/3 (real coin), 1/2 (digit of pi) |
| Stream of Observations Assumption (SOA) | [soa.md](docs/positions/soa.md) | `SOA.lean`, `SOAExamples.lean` | 1/2 |
| Perspective-Based Reasoning (PBR) | [pbr.md](docs/positions/pbr.md) | `PBR.lean`, `PBRExamples.lean` | 1/2 |

## Why there are different numbers

This project treats the "fault line" as precise, not rhetorical:
- changing selector changes centered posterior even with same prior and evidence;
- changing decision setup (one-shot vs repeated local offers) changes fair price.

See:
- `FaultLines.same_prior_same_evidence_different_posteriors`
- `sleepingBeauty_bet_faultline`
- `FaultLines.ppa_parameter_choice_matters` (same everything, different
  parameter/process split)
- `TwoSlot.beauty_vs_sailor` (same variables, prior and history; the SOA answers
  differently depending on whether the variable is indexical)
- `selfLocating_selector_arbitrary` (for a self-locating question, selectors can
  produce every value in `[0, 1]`; PBR declines to pick one)
- `Derivation.derivation_summary` (two world models derive the same selector and are
  validated by the same observations, yet answer `1/2` and `1/3`: the SOA's
  convention is the choice of world model)

## Build and check

From the `anthropics` directory:

```bash
lake update
lake build Anthropics
```

(`lake build` with no target does not build the library, because the lakefile
declares no default target.)

Optional:

```bash
lake env lean Anthropics/Core.lean
lake env lean Anthropics/SleepingBeautyModel.lean
lake env lean Anthropics/SleepingBeauty.lean
lake env lean Anthropics/PPA.lean
lake env lean Anthropics/PPAExamples.lean
lake env lean Anthropics/SOA.lean
lake env lean Anthropics/SOAExamples.lean
lake env lean Anthropics/PBR.lean
lake env lean Anthropics/PBRExamples.lean
```

## Minimal Lean orientation

- `def` introduces a definition.
- `theorem` states and proves a proposition.
- `by` starts a proof script.
- `simp`, `rw`, `ring_nf`, `norm_num` are proof tactics used for algebraic steps.

You can read theorem statements without understanding tactic details; the names and
doc comments are intended to carry the mathematical meaning.