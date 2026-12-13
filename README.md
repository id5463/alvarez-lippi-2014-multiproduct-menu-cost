# Price Setting with Menu Cost for Multiproduct Firms (Lean 4 Formalization)

[![Lean Action CI](https://github.com/id5463/alvarez-lippi-2014-multiproduct-menu-cost/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/id5463/alvarez-lippi-2014-multiproduct-menu-cost/actions/workflows/lean_action_ci.yml)

Lean 4 / Mathlib (`v4.34.0`) formalization of Propositions 1–7 from:

> Fernando Alvarez and Francesco Lippi (2014). *Price Setting with Menu Cost for Multiproduct Firms*. **Econometrica**, 82(1): 89–135. NBER Working Paper w18908. DOI: `10.3982/ECTA10662`.

## Module Overview

- [`AlvarezLippiMenuCost.lean`](AlvarezLippiMenuCost.lean) — Root library module importing all formalization components.
- [`AlvarezLippiMenuCost/RadialHJB.lean`](AlvarezLippiMenuCost/RadialHJB.lean) — Exact $O(n)$ radial Laplacian identity (both via `InnerProductSpace.Laplacian` on `EuclideanSpace ℝ (Fin n)` and coordinate second derivatives on `Fin n → ℝ`), plus Propositions 1–2 (ergodic and discounted radial HJB solutions, smooth-pasting free boundary existence and uniqueness, QVI verification, comparative statics, and the $r \to 0^+$ limit).
- [`AlvarezLippiMenuCost/StationaryDistribution.lean`](AlvarezLippiMenuCost/StationaryDistribution.lean) — Propositions 3–4 (backward ODEs with uniqueness for Squared Bessel first hitting-time moments, adjustment frequency $N_a(n) = n\sigma^2/\bar{y}$, duration variance and $CV^2(\tau) = 2/(n+2) \to 0$, and the closed-form stationary radial density $h_n(y)$ solving the Fokker–Planck ODE for $n = 1$, $n = 2$, and $n \ge 3$).
- [`AlvarezLippiMenuCost/PriceChangeDistribution.lean`](AlvarezLippiMenuCost/PriceChangeDistribution.lean) — Proposition 5 (conditional marginal price-change measure `priceChangeMeasure` via symmetric two-point Dirac mixture for $n=1$ and Beta sphere-projection density for $n \ge 2$, total mass $1$, exact 2nd and 4th moments, exact kurtosis $3n/(n+2)$, monotonicity and convergence to $3$, and pointwise Gaussian convergence of the standardized density as $n \to \infty$).
- [`AlvarezLippiMenuCost/ImpulseResponse.lean`](AlvarezLippiMenuCost/ImpulseResponse.lean) — Propositions 6–7 (Kolmogorov backward PDE for the CIR kernel $m_1(p)$, exact first-order cumulative impulse response $\mathrm{CIR}'(0)$, kurtosis sufficient-statistic theorem $\mathrm{CIR}'(0) = \mathrm{Kurt}(\Delta p_i)/(6 N_a)$, Golosov–Lucas $n=1$ and deterministic Taylor $n \to \infty$ limits, and joint concrete parametric witnesses for $n=1,2,4$ and $r=1$).

## Paper-to-Lean Theorem Mapping

| Paper Result | Lean Declaration(s) | File |
|---|---|---|
| $O(n)$ Radial Laplacian Identity: $\Delta v(\|p\|^2) = 4\|p\|^2 v''(\|p\|^2) + 2n v'(\|p\|^2)$ | `radial_laplacian_formula`, `radial_laplacian_formula_contDiff`, `radial_laplacian_formula_pi` | [`RadialHJB.lean`](AlvarezLippiMenuCost/RadialHJB.lean) |
| Proposition 1: Ergodic HJB PDE/ODE Solution | `ergodic_hjb_solution` | [`RadialHJB.lean`](AlvarezLippiMenuCost/RadialHJB.lean) |
| Proposition 1: Optimal Ergodic Threshold & Smooth Pasting | `optimal_threshold_formula` | [`RadialHJB.lean`](AlvarezLippiMenuCost/RadialHJB.lean) |
| Proposition 1: QVI Verification & Global Threshold Optimality | `qvi_verification` | [`RadialHJB.lean`](AlvarezLippiMenuCost/RadialHJB.lean) |
| Proposition 1: Comparative Statics in $(n, \psi, \sigma, B)$ | `ergodic_comparative_statics` | [`RadialHJB.lean`](AlvarezLippiMenuCost/RadialHJB.lean) |
| Proposition 2: Globally Convergent Discounted HJB Power Series | `discounted_hjb_power_series` | [`RadialHJB.lean`](AlvarezLippiMenuCost/RadialHJB.lean) |
| Proposition 2: Discounted Free Boundary Existence & Uniqueness ($r > 0$) | `discounted_smooth_pasting_exists_unique` | [`RadialHJB.lean`](AlvarezLippiMenuCost/RadialHJB.lean) |
| Proposition 2: Convergence $\bar{y}_r(n) \to \bar{y}(n)$ as $r \to 0^+$ | `discounted_threshold_tendsto_ergodic` | [`RadialHJB.lean`](AlvarezLippiMenuCost/RadialHJB.lean) |
| Proposition 3: Expected First Hitting Time ODE & Uniqueness | `expected_hitting_time_ode` | [`StationaryDistribution.lean`](AlvarezLippiMenuCost/StationaryDistribution.lean) |
| Proposition 3: Adjustment Frequency $N_a(n) = n\sigma^2 / \bar{y}$ | `adjustment_frequency_formula` | [`StationaryDistribution.lean`](AlvarezLippiMenuCost/StationaryDistribution.lean) |
| Proposition 3: Second Moment Backward ODE & Uniqueness | `hitting_time_second_moment_ode` | [`StationaryDistribution.lean`](AlvarezLippiMenuCost/StationaryDistribution.lean) |
| Proposition 3: Duration Variance & $CV^2(\tau) = 2/(n+2) \to 0$ | `duration_variance_and_cv` | [`StationaryDistribution.lean`](AlvarezLippiMenuCost/StationaryDistribution.lean) |
| Proposition 4: Stationary Density Fokker–Planck / KFE ODE, Positivity & Boundary | `stationary_density_kfe`, `stationary_density_pos`, `stationary_density_boundary` | [`StationaryDistribution.lean`](AlvarezLippiMenuCost/StationaryDistribution.lean) |
| Proposition 4: Unit Integral & Expected Squared Price Gap $E[y]$ | `stationary_density_integrates_one`, `stationary_expected_sq_gap` | [`StationaryDistribution.lean`](AlvarezLippiMenuCost/StationaryDistribution.lean) |
| Proposition 5: Marginal Price-Change Normalization, 2nd & 4th Moments | `price_change_density_integrates_one`, `price_change_second_moment`, `price_change_fourth_moment` | [`PriceChangeDistribution.lean`](AlvarezLippiMenuCost/PriceChangeDistribution.lean) |
| Proposition 5: Exact Kurtosis $3n/(n+2)$, Monotonicity & Limit $\to 3$ | `price_change_kurtosis`, `price_change_kurtosis_strictMono`, `price_change_kurtosis_tendsto_three` | [`PriceChangeDistribution.lean`](AlvarezLippiMenuCost/PriceChangeDistribution.lean) |
| Proposition 5: Pointwise Gaussian Limit of Standardized Density | `standardized_price_change_tendsto_gaussian` | [`PriceChangeDistribution.lean`](AlvarezLippiMenuCost/PriceChangeDistribution.lean) |
| Proposition 6: CIR Backward Kolmogorov PDE & Absorbing Boundary | `cir_pde_exact_solution` | [`ImpulseResponse.lean`](AlvarezLippiMenuCost/ImpulseResponse.lean) |
| Proposition 7: Exact First-Order Cumulative Impulse Response $\mathrm{CIR}'(0)$ | `cir_exact_formula` | [`ImpulseResponse.lean`](AlvarezLippiMenuCost/ImpulseResponse.lean) |
| Proposition 7: Kurtosis Sufficient Statistic $\mathrm{CIR}'(0) = \mathrm{Kurt}(\Delta p_i)/(6 N_a)$ | `cir_kurtosis_sufficient_statistic` | [`ImpulseResponse.lean`](AlvarezLippiMenuCost/ImpulseResponse.lean) |
| Proposition 7: Comparative Statics, Golosov–Lucas ($n=1$) & Taylor ($n\to\infty$) Limits | `cir_comparative_statics_and_limits`, `cir_strictMono`, `cir_golosov_lucas_limit`, `cir_tendsto_taylor_limit` | [`ImpulseResponse.lean`](AlvarezLippiMenuCost/ImpulseResponse.lean) |
| Concrete Parametric Witnesses ($n=1,2,4$ and $r=1$) | `alvarez_lippi_concrete_witness` | [`ImpulseResponse.lean`](AlvarezLippiMenuCost/ImpulseResponse.lean) |

## Scope Notes

- **Analytical PDE/ODE and Measure-Theoretic Scope**: The formalization proves the exact $n$-dimensional radial PDE reductions, series convergence, smooth-pasting free-boundary existence/uniqueness, QVI verification, backward/forward ODE uniqueness, closed-form stationary and marginal Beta/Dirac measures, exact moment/kurtosis identities, pointwise standardized Gaussian convergence, and exact first-order CIR formulas completely inside Lean 4 / Mathlib using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Modeling Boundaries**: Continuous-time Itô stochastic calculus and sample-path Brownian/Squared-Bessel constructions on filtered probability spaces (e.g., Dynkin's formula over arbitrary adapted impulse-control stopping policies) are not constructed; instead, value functions, hitting-time moments, stationary densities, and the CIR kernel are characterized via their exact HJB/QVI, backward/forward ODE/PDE systems, and explicit conditional measures. In Proposition 5, Gaussian convergence is proved pointwise for the standardized densities rather than weak convergence of measures, and Proposition 7 proves the exact first-order monetary shock response $\mathrm{CIR}'(0)$ rather than the full time path $\mathrm{CIR}(t)$.

## Verification

Run the standalone verification script (checks zero `sorry`/`admit`/`axiom`/`unsafe`, builds the entire project, and audits every `AlvarezLippiMenuCost.*` declaration for standard Lean axioms only):

```bash
bash verify.sh
```
