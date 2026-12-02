# Parametric Process Assumption (PPA)

[Back to README](../../README.md#theory-positions-modeled-explicitly)

- Source: Onid, ["The PPA: A New Approach to Anthropics"](https://www.lesswrong.com/posts/QCCnqY54W4YPXvYLm/the-ppa-a-new-approach-to-anthropics) (LessWrong).
- Lean objects: `ppaSelector`, `expectedObservers` in
  [`Anthropics/PPA.lean`](../../Anthropics/PPA.lean); case studies in
  [`Anthropics/PPAExamples.lean`](../../Anthropics/PPAExamples.lean).
- Idea: split each world into **parameters** (fixed-but-unknown facts, e.g. a digit
  of pi or the propensity for life, treated SSA-ishly) and **process** (genuine
  randomness, treated SIA-ishly), via a map `param : W → Θ`. Weights:
  `P(w, o) ∝ P(w) / E[n | param w, n > 0]`.
- The parameter split is one more modeling choice. So the PPA is another selector,
  and it makes the selector's underdetermination explicit and parametric.
- General results:
  - `ppa_param_mass`: the parameter marginal is `P(θ, n > 0)`, so there is no
    presumptuousness;
  - `ppa_worldPosterior_eq_sia`: all process (`Θ` a subsingleton) gives the SIA;
  - `ppa_worldPosterior_eq_ssa`: all parameter (`param` injective) gives the SSA.
- Sleeping Beauty: a real coin gives `ppa_coin_heads_given_awake = 1/3`. If the
  coin is replaced by the parity of the googolth digit of pi, the result is
  `ppa_pi_heads_given_awake = 1/2` and `ppa_pi_tuesday_given_awake = 1/4`.
- Finite Basic Model: a toy grid universe with propensity as the parameter and
  chain lengths as the process. Given "I am first in my chain":
  - SIA: `P(high propensity) = 2/3` (presumptuous);
  - SSA: `P(long chain) = 13/35` (Doomsday);
  - PPA: both stay at `1/2` (`basicModel_summary`).
