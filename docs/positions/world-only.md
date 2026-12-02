# World-only updating (selector-free)

[Back to README](../../README.md#theory-positions-modeled-explicitly)

- Lean object: `worldPosteriorOnly` in
  [`Anthropics/SleepingBeauty.lean`](../../Anthropics/SleepingBeauty.lean)
- Intuition: update only at world level; no centered selector.
- Result in this toy setup:
  - `world_only_awake_heads = 1/2`
  - `world_only_monday_heads = 1/2`
- [Perspective-Based Reasoning](pbr.md) derives this rule from first principles
  and says when it applies (`pbrCredence_world`).
