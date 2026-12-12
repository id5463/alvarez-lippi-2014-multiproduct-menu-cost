# Price Setting with Menu Cost for Multiproduct Firms

> **Status**: Planned / Starting formalization this week (initial scaffolding only; proofs not yet started).

- **Authors**: Fernando Alvarez, Francesco Lippi (2014)
- **Venue / IDs**: Econometrica, 82(1): 89–135 | NBER w18908 | DOI: 10.3982/ECTA10662

## Summary
Solves n-dimensional impulse control for multiproduct firms sharing a fixed menu cost. Reduces the QVI via O(n) rotational symmetry to a 1D radial Squared Bessel Process and proves convergence to the Calvo limit as n -> infinity.

## Target Theorems (Formalization Roadmap)
- [ ] Proposition 1-2 (Radial HJB Reduction & Smooth-Pasting Free Boundary Solution)
- [ ] Proposition 3-4 (Squared Bessel First Hitting Time & Stationary Distribution)
- [ ] Proposition 5-7 (Cumulative Impulse Response & Convergence to Calvo Limit)

## Mathlib4 Prerequisites & Gaps
Mathlib.Analysis.InnerProductSpace, SpecialFunctions.Pow, Calculus.FDeriv; Missing: Multidimensional Ito Formula & Radial Laplacian, Impulse Control QVI Verification, Squared Bessel Optional Stopping.
