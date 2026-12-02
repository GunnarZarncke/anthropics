# Stream of Observations Assumption (SOA)

[Back to README](../../README.md#theory-positions-modeled-explicitly)

- Source: Stuart Armstrong, ["Stream of Observations Assumption (SOA): a consistent
  anthropic probability theory that seems to avoid the paradoxes"](https://www.lesswrong.com/posts/T2wrZFgALd7i5DCzC/stream-of-observations-assumption-soa-a-consistent-anthropic)
  (LessWrong).
- Lean objects: `StreamSource`, `universalPrior`, `Validates`, `centeredSource`,
  `derivedPrior`, `derivedSelector`, `AnthropicSituation`, `PostAnthropicSituation` in
  [`Anthropics/SOA.lean`](../../Anthropics/SOA.lean); case studies in
  [`Anthropics/SOAExamples.lean`](../../Anthropics/SOAExamples.lean).
- Idea: the prior is over the agent's **stream of observations**, not over worlds.
  A `StreamSource` is a weighted family of generators, each producing a stream. The
  generators are programs (universal prior, `P_L(h) = Σ_{q→h} 2^{-|q|}`) or the
  internal variables of a world model `φ`. A history `h` *validates* `φ` when
  `P_L(h'|h) = (1-ε) P_φ(h'|h) + ε e(h'|h)` for all `h' ≥ h`. The agent then uses
  `φ`'s own credences given `h`.

## General results

- `credence_eq_expected_next`, `credence_martingale`: conservation of expected
  evidence, with death (a stream that stops) as an explicit branch. This is the
  sense in which the SOA is consistent;
- `mass_eq_sum_extend_add_stop`: death is exactly the semimeasure defect;
- `Validates.abs_sub_le`: a validated model predicts within `ε` of `P_L`;
- `validates_iff_of_agree_on_consistent`: models that differ only on worlds `h`
  has ruled out are validated together, so validation does not validate priors;
- `validates_replicate_iff`, `validates_scale_iff`: single universe, multiverse
  and copied-parallel worlds are indistinguishable, although their SIA mass
  differs by the number of copies (`mass_replicate`). So the SOA has no
  population preference (no Presumptuous Philosopher).

## Case studies

- Incubator Sleeping Beauty vs. Sailor's Child, on one shared centered model:
  - Beauty (room after validation): `beauty_heads_after_room = 1/2`, an anthropic
    situation (`beauty_anthropic_before_room`), matching SSA (`beauty_eq_ssa`);
  - Beauty (room before validation): `beautyEarly_heads = 1/2`, a post-anthropic
    situation (`beautyEarly_postAnthropic`);
  - Sailor's Child: `sailor_heads = 1/3`, never anthropic (`sailor_not_anthropic`),
    matching SIA (`sailor_eq_sia`);
  - `beauty_vs_sailor`: same variables, prior and history, different answers. The
    difference: Beauty's slot variable is indexical (`beauty_slot_indexical`), while
    for the child it is port order, irrelevant given tails
    (`sailor_slot_irrelevant_given_tails`).
- Duplication and forgetful Beauty (on the existing `SleepingBeauty` model): both
  are halfer during the experiment. Forgetful Beauty is a two-thirder on Wednesday
  (`forgetful_heads_after = 2/3`), equal to the surviving duplicate
  (`forgetful_after_eq_duplication`). There is no inconsistency, because the ended
  `(T, Mon)` stream carries the balancing mass (`forgetful_conservation`).

## How the SOA relates to selectors

**Given a world model, the selector is derived. Given only the
observations, it is not.**

- **Centered models are world models.** A centered model `(WorldPrior, Selector,
  Model W P (History O))` is a stream source, and its SOA credences are exactly
  `centeredPosterior` / `worldPosterior` (`centeredSource_credence`).
- **World models are centered models.** Conversely, a world model over centered
  states weights (world, agent) pairs directly. It factors into its world marginal
  (`derivedPrior`) and each agent's share of its world's weight
  (`derivedSelector`). The model *is* the centered model with that prior and
  selector (`centeredSource_derived`), so its SOA credences are centered posteriors
  under the derived selector (`credence_eq_centeredPosterior_derived`). Any other
  prior and selector reproducing the model have the same shares on every world of
  positive weight (`derivedSelector_unique`). Only the scale traded between prior and
  selector is conventional.
- **Observations do not fix the model.** Validation compares predictions only, so it
  sees only the model's *stream marginal*: how much weight produces each whole
  stream. Models with the same stream marginal are validated by exactly the same
  `L`, at every history and tolerance (`validates_iff_of_stopMass_eq`). What exact
  validation does fix is every proposition settled by the stream itself, i.e. its
  continuation and when it stops (`credence_stream_eq_of_validates_zero`).

So the convention does not disappear. It moves from "choose a selector" to "choose
the world model and its internal variables", which the post guides by simplicity
(left abstract here as the predicate `Simple`). Two examples make this concrete:

- *Copies* (`copies_not_identified`): one world, two copies with the same stream.
  For every `t ∈ [0, 1]`, the model splitting the mass `t : 1 - t` is validated
  exactly by the symmetric model, and gives "I am `l`" credence `t`. This is the
  stream-side counterpart of PBR's `selfLocating_selector_arbitrary`.
- *Deriving a selector* (`derivation_summary`): two Sleeping Beauty world models,
  given with no prior or selector: "fair coin, then a random day on tails"
  (`1/2, 1/4, 1/4`) and "each awakening is equally likely to be this one" (`1/3`
  each). Both derive the existing `halferSelector` (`coin_selector`,
  `awakening_selector`). They differ in the derived world prior (`coin_prior`,
  `awakening_prior`: heads `1/2` vs `1/3`). They are validated together, yet answer
  `1/2` and `1/3`. With normalized shares, the SIA-vs-SSA difference sits in the
  world marginal, not in the selector.

## What "my stream" commits to

Turning a world model into streams already involves choices the post leaves implicit:
what one stream is (in fission), when a stream ends (memory erasure), how weight
divides among continuations, and which subjects could be mine. The
[individuation layer](../individuation.md) makes these explicit. In its terms the SOA
uses memory continuity, lets fission branch, and splits weight among continuations
(`splitFlow`). This choice matters:

- splitting conserves weight, so present-tense credences do not depend on future
  branching (`now_conserving`, `split_now`);
- copying weight instead (SIA-style) inflates the weight of the shared past and changes
  the prediction of the next observation: in duplication, `P(I see room A)` is `3/4`
  when splitting and `2/3` when copying (`flow_faultline`);
- a memory cut acts like a branch: forgetful Beauty on Wednesday answers like the
  duplicated Beauty in room A (`cut_eq_branch`).

## Left abstract

As the post leaves them informal: the actual (uncomputable) universal prior,
*which* models a language validates (a hypothesis, idealized by `validates_refl`
in the examples), and "low Kolmogorov complexity" in the post-anthropic condition
(a predicate `Simple`).
