/-
Copyright (c) 2026 Alvarez-Lippi 2014 Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlvarezLippiMenuCost.RadialHJB
import AlvarezLippiMenuCost.StationaryDistribution
import AlvarezLippiMenuCost.PriceChangeDistribution
import AlvarezLippiMenuCost.ImpulseResponse

/-!
# Alvarez & Lippi (2014): Price Setting with Menu Cost for Multiproduct Firms

Root library module re-exporting all formalized propositions from:
- Fernando Alvarez and Francesco Lippi (2014),
  "Price Setting with Menu Cost for Multiproduct Firms",
  *Econometrica*, 82(1): 89–135 (DOI: 10.3982/ECTA10662).

Modules:
- `AlvarezLippiMenuCost.RadialHJB`: O(n) radial Laplacian identity and Propositions 1–2
  (ergodic and discounted radial HJB solutions, smooth-pasting free boundary, QVI verification,
  comparative statics, and convergence as `r → 0⁺`).
- `AlvarezLippiMenuCost.StationaryDistribution`: Propositions 3–4
  (Squared Bessel first hitting time moments, duration variance and `CV^2`,
  and exact stationary radial distribution solving the Fokker–Planck ODE).
- `AlvarezLippiMenuCost.PriceChangeDistribution`: Proposition 5
  (conditional marginal price-change measure and Beta density, moments, exact kurtosis
  `3n/(n+2)`, and pointwise Gaussian convergence as `n → ∞`).
- `AlvarezLippiMenuCost.ImpulseResponse`: Propositions 6–7 and concrete witnesses
  (Kolmogorov backward PDE for the CIR kernel, exact `CIR'(0)` formula,
  kurtosis sufficient statistic, limits as `n = 1` and `n → ∞`, and parametric witnesses).
-/
