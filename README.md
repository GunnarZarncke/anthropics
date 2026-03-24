# Anthropics (Lean Formalization)

This repository is a Lean 4 formalization of anthropic reasoning, centered on the
Sleeping Beauty problem and its nearby distinctions.

The project is written so that:
- generic anthropic machinery lives in `Anthropics/Core.lean`,
- Sleeping Beauty-specific modeling lives in `Anthropics/SleepingBeautyModel.lean`,
- decision-theoretic and world-only extensions live in `Anthropics/SleepingBeauty.lean`.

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

## Theory positions modeled explicitly

### 1) Centered Awakening-Count (Thirder-like)

- Lean object: `thirderSelector`
- Intuition: each actual awakening gets equal local mass.
- Main result under coarse awakening evidence:
  - `thirder_centered_heads_given_awake = 1/3`
- Monday result:
  - `thirder_centered_heads_given_monday = 1/2`

### 2) Centered Split-World-Mass (Halfer-like centered variant)

- Lean object: `halferSelector`
- Intuition: each world has fixed total local mass, split uniformly among its
  centered states.
- Main result under coarse awakening evidence:
  - `splitWorldMass_centered_heads_given_awake = 1/2`
- Monday result in this centered model:
  - `splitWorldMass_centered_heads_given_monday = 2/3`

### 3) World-only updating (selector-free)

- Lean object: `worldPosteriorOnly` in `Anthropics/SleepingBeauty.lean`
- Intuition: update only at world level; no centered selector.
- Result in this toy setup:
  - `world_only_awake_heads = 1/2`
  - `world_only_monday_heads = 1/2`

## Why there are different numbers

This project treats the "fault line" as precise, not rhetorical:
- changing selector changes centered posterior even with same prior and evidence;
- changing decision setup (one-shot vs repeated local offers) changes fair price.

See:
- `FaultLines.same_prior_same_evidence_different_posteriors`
- `sleepingBeauty_bet_faultline`

## Build and check

From the `anthropics` directory:

```bash
lake update
lake build
```

Optional:

```bash
lake env lean Anthropics/Core.lean
lake env lean Anthropics/SleepingBeautyModel.lean
lake env lean Anthropics/SleepingBeauty.lean
```

## Minimal Lean orientation

- `def` introduces a definition.
- `theorem` states and proves a proposition.
- `by` starts a proof script.
- `simp`, `rw`, `ring_nf`, `norm_num` are proof tactics used for algebraic steps.

You can read theorem statements without understanding tactic details; the names and
doc comments are intended to carry the mathematical meaning.