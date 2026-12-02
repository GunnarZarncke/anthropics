# Perspective-Based Reasoning (PBR)

[Back to README](../../README.md#theory-positions-modeled-explicitly)

- Source: dadadarren, ["The First-Person Perspective Is Not A Random Sample"](https://www.lesswrong.com/posts/heSbtt29bv5KRoyZa/the-first-person-perspective-is-not-a-random-sample)
  (LessWrong).
- Lean objects: `SelfLocating`, `pbrCredence`, `worldContent`, `FirstPerson`, `Me`
  in [`Anthropics/PBR.lean`](../../Anthropics/PBR.lean); case studies in
  [`Anthropics/PBRExamples.lean`](../../Anthropics/PBRExamples.lean).
- Idea: the first person is a primitive fact, not a random sample. So PBR uses
  **no selector**. A credence is `Option ℝ`:
  - `none` for a *self-locating* proposition, where two live states of the same
    world, both consistent with my evidence, disagree on it;
  - otherwise selector-free world-level conditioning on "*I* exist with this
    evidence in `w`" (`worldContent`), reusing `worldPosteriorOnly`.

## General results

- `selfLocating_selector_arbitrary`: for a self-locating proposition, every value
  in `[0, 1]` is the centered posterior under some selector. The number is pure
  convention, and SSA, SIA and FNC each pick one by positing a sampling process;
- `pbrCredence_world`: PBR credence in a world is `worldPosteriorOnly`;
- `pbr_eq_sia`, `sia_eq_ssa_of_firstPerson`: in a *first-person model* (one
  centered state per world: uncertainty about a process acting on me), nothing is
  self-locating and PBR, SIA and SSA all agree.

## Case studies

- Sleeping Beauty: double-halving, `pbr_heads_given_awake = 1/2` and
  `pbr_heads_given_monday = 1/2`, derived rather than hand-coded. "Is it Tuesday
  now?" has no value (`pbr_tuesday_no_value`), and any value is reachable
  (`tuesday_any_value`);
- Fission: `fission_no_value`, while SSA and SIA both say `1/2`;
- Repeated fission: "I was L every time" has no value (`repeated_no_value`),
  while a random sample was L every time with probability `1/2^n`
  (`random_sample_alwaysL`), "a different question";
- Hats: `hat_credence = 1/10`, with SIA and SSA agreeing (`hat_sia_ssa`);
- Incubator: fixed creation per room gives no value (`fixed_no_value`; SSA says
  `1/100`), random assignment gives `assigned_credence = 1/100`.

## Relation to the SOA

In the terms of the [individuation layer](../individuation.md), PBR accepts any
individuation but no flow: it puts no measure on which branch or which root is mine.
So it refuses "I will see room A" after a duplication (`pbr_room_no_value`), where the
SOA's split flow says `3/4`. It also double-halves "heads given room A"
(`pbr_heads_roomA = 1/2`), where the SOA says `2/3`.

## Caveat

Conditioning on "*someone* in `w` has this experience" would be FNC, which the
post rejects. When experiences come from a random process, model the process as
acting on the first person (a `FirstPerson` model).
