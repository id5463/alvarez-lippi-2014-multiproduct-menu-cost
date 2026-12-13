/-
Copyright (c) 2026 Alvarez-Lippi 2014 Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlvarezLippiMenuCost.RadialHJB
import AlvarezLippiMenuCost.StationaryDistribution
import AlvarezLippiMenuCost.PriceChangeDistribution

/-!
# Cumulative Impulse Response & Kurtosis Sufficient Statistic (Propositions 6–7)

Formalization of Propositions 6 and 7 of Alvarez & Lippi (2014),
"Price Setting with Menu Cost for Multiproduct Firms" (*Econometrica* 82(1): 89–135):

- `cir_pde_exact_solution` (**Proposition 6**):
  The impulse-response kernel `m_1(p) = ((ybar - ‖p‖^2) * p 0) / ((n + 2) * σ^2)` solves the
  exact `n`-dimensional Kolmogorov backward PDE `(σ^2 / 2) * Δ m_1(p) = -p 0` (proven both via
  `InnerProductSpace.Laplacian` on `EuclideanSpace ℝ (Fin n)` and via coordinate second derivatives
  on `Fin n → ℝ`) with absorbing boundary condition `m_1(p) = 0` on `‖p‖^2 = ybar`.
- `cir_exact_formula`, `cir_kurtosis_sufficient_statistic`, `cir_strictMono`,
  `cir_golosov_lucas_limit`, `cir_tendsto_taylor_limit` (**Proposition 7**):
  Integrating `∂m_1 / ∂p_0` against the conditional marginal price-change measure
  (Proposition 5) and the stationary radial distribution (Proposition 4) yields the exact
  Cumulative Impulse Response
  `CIR'(0) = ybar / (2 * (n + 2) * σ^2) = n / (2 * (n + 2) * N_a) = Kurt(Δp_i) / (6 * N_a)`,
  monotone increasing in `n`, equal to `1 / (6 * N_a)` in the Golosov–Lucas (`n = 1`) boundary,
  and converging to the deterministic Taylor limit `1 / (2 * N_a)` (`3×` Golosov–Lucas and half
  of Calvo's `1 / N_a`) as `n → ∞`.
- `alvarez_lippi_concrete_witness`:
  Concrete parametric witness instantiations for `n = 1`, `n = 2`, `n = 4`, and discounted
  `r = 1` verifying joint satisfiability of all hypotheses across all modules.
-/

noncomputable section

open scoped Real Topology ENNReal Interval InnerProductSpace Laplacian
open Filter Set MeasureTheory InnerProductSpace

namespace AlvarezLippiMenuCost

section Proposition6

/-- Impulse-response backward PDE kernel on `Fin n → ℝ`:
`m_1(p) = ((ybar - ‖p‖^2) * p 0) / ((n + 2) * σ^2)`. -/
def cirKernel (n : ℕ) (hn : 0 < n) (σ ybar : ℝ) (p : Fin n → ℝ) : ℝ :=
  ((ybar - sqNorm n p) * p ⟨0, hn⟩) / (((n : ℝ) + 2) * σ ^ 2)

/-- First-coordinate partial derivative `∂m_1 / ∂p_0 = (ybar - ‖p‖^2 - 2 * p_0^2) / ((n + 2) * σ^2)`. -/
def cirKernelDeriv0 (n : ℕ) (hn : 0 < n) (σ ybar : ℝ) (p : Fin n → ℝ) : ℝ :=
  (ybar - sqNorm n p - 2 * (p ⟨0, hn⟩) ^ 2) / (((n : ℝ) + 2) * σ ^ 2)

/-- Impulse-response backward PDE kernel on `EuclideanSpace ℝ (Fin n)`. -/
def cirKernelEuclid (n : ℕ) (hn : 0 < n) (σ ybar : ℝ) (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((ybar - ‖p‖ ^ 2) * p ⟨0, hn⟩) / (((n : ℝ) + 2) * σ ^ 2)

lemma hasDerivAt_cirKernel_coord0 (n : ℕ) (hn : 0 < n) (σ ybar : ℝ) (p : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => cirKernel n hn σ ybar (Function.update p ⟨0, hn⟩ t))
      (cirKernelDeriv0 n hn σ ybar p) (p ⟨0, hn⟩) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let rest : ℝ := ∑ j ∈ Finset.univ.erase i₀, (p j) ^ 2
  have hsq_update : ∀ t : ℝ, sqNorm n (Function.update p i₀ t) = rest + t ^ 2 := by
    intro t
    unfold sqNorm
    rw [← Finset.add_sum_erase Finset.univ (fun j : Fin n => (Function.update p i₀ t j) ^ 2)
      (Finset.mem_univ i₀), Function.update_self]
    have hrest : ∑ j ∈ Finset.univ.erase i₀, (Function.update p i₀ t j) ^ 2 = rest := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest]
    ring
  have hsq_p : sqNorm n p = rest + (p i₀) ^ 2 := by
    simpa [Function.update_eq_self] using hsq_update (p i₀)
  have hfun : (fun t : ℝ => cirKernel n hn σ ybar (Function.update p i₀ t)) =
      fun t : ℝ => ((ybar - rest) * t - t ^ 3) / (((n : ℝ) + 2) * σ ^ 2) := by
    ext t
    unfold cirKernel
    rw [hsq_update t, Function.update_self]
    congr 1
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ => (ybar - rest) * t) (ybar - rest) (p i₀) := by
    simpa using (hasDerivAt_id (p i₀)).const_mul (ybar - rest)
  have hcub : HasDerivAt (fun t : ℝ => t ^ 3) (3 * (p i₀) ^ 2) (p i₀) := by
    simpa using hasDerivAt_pow 3 (p i₀)
  have hdiff := (hlin.sub hcub).div_const (((n : ℝ) + 2) * σ ^ 2)
  refine (hdiff.congr_of_eventuallyEq (Eventually.of_forall fun _ => by dsimp)).congr_deriv ?_
  unfold cirKernelDeriv0
  rw [hsq_p]
  ring

/-- **Proposition 6**: Exact solution to the `n`-dimensional Kolmogorov backward PDE for the
cumulative impulse response:
1. Absorbing boundary: `m_1(p) = 0` when `‖p‖^2 = ybar`;
2. First-coordinate partial derivative `∂m_1 / ∂p_0 = (ybar - ‖p‖^2 - 2 * p_0^2) / ((n + 2) * σ^2)`;
3. Coordinate Laplacian PDE on `Fin n → ℝ`: `(σ^2 / 2) * coordLaplacian m_1 p = -p 0`;
4. Euclidean Laplacian PDE on `EuclideanSpace ℝ (Fin n)`: `(σ^2 / 2) * Δ m_1 p = -p 0`. -/
theorem cir_pde_exact_solution (n : ℕ) (hn : 0 < n) {σ ybar : ℝ} (hσ : σ ≠ 0) :
    (∀ p : Fin n → ℝ, sqNorm n p = ybar → cirKernel n hn σ ybar p = 0) ∧
    (∀ p : EuclideanSpace ℝ (Fin n), ‖p‖ ^ 2 = ybar → cirKernelEuclid n hn σ ybar p = 0) ∧
    (∀ p : Fin n → ℝ,
      HasDerivAt (fun t : ℝ => cirKernel n hn σ ybar (Function.update p ⟨0, hn⟩ t))
        (cirKernelDeriv0 n hn σ ybar p) (p ⟨0, hn⟩)) ∧
    (∀ p : Fin n → ℝ,
      (σ ^ 2 / 2) * coordLaplacian (cirKernel n hn σ ybar) p = -p ⟨0, hn⟩) ∧
    (∀ p : EuclideanSpace ℝ (Fin n),
      (σ ^ 2 / 2) * Δ (cirKernelEuclid n hn σ ybar) p = -p ⟨0, hn⟩) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have h_bd_pi : ∀ p : Fin n → ℝ, sqNorm n p = ybar → cirKernel n hn σ ybar p = 0 := by
    intro p hp
    simp [cirKernel, hp]
  have h_bd_eu : ∀ p : EuclideanSpace ℝ (Fin n), ‖p‖ ^ 2 = ybar → cirKernelEuclid n hn σ ybar p = 0 := by
    intro p hp
    simp [cirKernelEuclid, hp]
  have h_deriv0 := hasDerivAt_cirKernel_coord0 n hn σ ybar
  have h_coord_pde : ∀ p : Fin n → ℝ,
      (σ ^ 2 / 2) * coordLaplacian (cirKernel n hn σ ybar) p = -p i₀ := by
    intro p
    unfold coordLaplacian
    let K : ℝ := ((n : ℝ) + 2) * σ ^ 2
    have hterm0 :
        iteratedDeriv 2 (fun t : ℝ => cirKernel n hn σ ybar (Function.update p i₀ t)) (p i₀) =
          -(6 * p i₀) / K := by
      let rest : ℝ := ∑ j ∈ Finset.univ.erase i₀, (p j) ^ 2
      have hsq_update : ∀ t : ℝ, sqNorm n (Function.update p i₀ t) = rest + t ^ 2 := by
        intro t
        unfold sqNorm
        rw [← Finset.add_sum_erase Finset.univ (fun j : Fin n => (Function.update p i₀ t j) ^ 2)
          (Finset.mem_univ i₀), Function.update_self]
        have hrest : ∑ j ∈ Finset.univ.erase i₀, (Function.update p i₀ t j) ^ 2 = rest :=
          Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest]
        ring
      have hfun : (fun t : ℝ => cirKernel n hn σ ybar (Function.update p i₀ t)) =
          fun t : ℝ => ((ybar - rest) * t - t ^ 3) / K := by
        ext t
        unfold cirKernel K
        rw [hsq_update t, Function.update_self]
        congr 1
        ring
      have hd1 : deriv (fun t : ℝ => cirKernel n hn σ ybar (Function.update p i₀ t)) =
          fun t : ℝ => (ybar - rest - 3 * t ^ 2) / K := by
        ext t
        rw [hfun]
        have hlin : HasDerivAt (fun s : ℝ => (ybar - rest) * s) (ybar - rest) t := by
          simpa using (hasDerivAt_id t).const_mul (ybar - rest)
        have hcub : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
          simpa using hasDerivAt_pow 3 t
        have hd := ((hlin.sub hcub).div_const K).congr_of_eventuallyEq (Eventually.of_forall fun _ => by dsimp)
        exact hd.deriv
      have hd2 : HasDerivAt (fun t : ℝ => (ybar - rest - 3 * t ^ 2) / K) (-(6 * p i₀) / K) (p i₀) := by
        have hsq : HasDerivAt (fun s : ℝ => 3 * s ^ 2) (3 * (2 * p i₀)) (p i₀) := by
          simpa using (hasDerivAt_pow 2 (p i₀)).const_mul 3
        have hsub := ((hasDerivAt_const (p i₀) (ybar - rest)).sub hsq).div_const K
        exact (hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ => by dsimp)).congr_deriv (by ring)
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv]
    have hterm_ne : ∀ i : Fin n, i ≠ i₀ →
        iteratedDeriv 2 (fun t : ℝ => cirKernel n hn σ ybar (Function.update p i t)) (p i) =
          -(2 * p i₀) / K := by
      intro i hi
      let rest : ℝ := ∑ j ∈ Finset.univ.erase i, (p j) ^ 2
      have hsq_update : ∀ t : ℝ, sqNorm n (Function.update p i t) = rest + t ^ 2 := by
        intro t
        unfold sqNorm
        rw [← Finset.add_sum_erase Finset.univ (fun j : Fin n => (Function.update p i t j) ^ 2)
          (Finset.mem_univ i), Function.update_self]
        have hrest : ∑ j ∈ Finset.univ.erase i, (Function.update p i t j) ^ 2 = rest :=
          Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest]
        ring
      have hfun : (fun t : ℝ => cirKernel n hn σ ybar (Function.update p i t)) =
          fun t : ℝ => ((ybar - rest) * p i₀ - p i₀ * t ^ 2) / K := by
        ext t
        unfold cirKernel K
        rw [hsq_update t, Function.update_of_ne hi.symm]
        congr 1
        ring
      have hd1 : deriv (fun t : ℝ => cirKernel n hn σ ybar (Function.update p i t)) =
          fun t : ℝ => -(2 * p i₀ * t) / K := by
        ext t
        rw [hfun]
        have hsq : HasDerivAt (fun s : ℝ => p i₀ * s ^ 2) (p i₀ * (2 * t)) t := by
          simpa using (hasDerivAt_pow 2 t).const_mul (p i₀)
        have hd := (((hasDerivAt_const t ((ybar - rest) * p i₀)).sub hsq).div_const K).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => by dsimp)
        exact hd.congr_deriv (by ring) |>.deriv
      have hd2 : HasDerivAt (fun t : ℝ => -(2 * p i₀ * t) / K) (-(2 * p i₀) / K) (p i) := by
        have hm := ((hasDerivAt_id (p i)).const_mul (-(2 * p i₀))).div_const K
        exact (hm.congr_of_eventuallyEq (Eventually.of_forall fun _ => by dsimp; ring)).congr_deriv (by ring)
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hterm0]
    have hsum_rest : ∑ i ∈ Finset.univ.erase i₀,
        iteratedDeriv 2 (fun t : ℝ => cirKernel n hn σ ybar (Function.update p i t)) (p i) =
        ((n : ℝ) - 1) * (-(2 * p i₀) / K) := by
      have hcongr : ∀ i ∈ Finset.univ.erase i₀,
          iteratedDeriv 2 (fun t : ℝ => cirKernel n hn σ ybar (Function.update p i t)) (p i) =
            -(2 * p i₀) / K := fun i hi => hterm_ne i (Finset.ne_of_mem_erase hi)
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
    rw [hsum_rest]
    dsimp only [K]
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    field_simp
    ring
  have h_eu_pde : ∀ p : EuclideanSpace ℝ (Fin n),
      (σ ^ 2 / 2) * Δ (cirKernelEuclid n hn σ ybar) p = -p i₀ := by
    intro p
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
    let innerCLM :
        EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      { toFun := fun x => innerSL ℝ x
        map_add' := fun x y => map_add (innerSL ℝ) x y
        map_smul' := fun c x => by ext z; simp
        cont := (innerSL ℝ).continuous }
    let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ (b i₀)
    have hℓ_apply : ∀ x : EuclideanSpace ℝ (Fin n), ℓ x = x i₀ := fun x =>
      EuclideanSpace.basisFun_inner (ι := Fin n) (𝕜 := ℝ) x i₀
    let K : ℝ := ((n : ℝ) + 2) * σ ^ 2
    have hinnerCLM_apply : ∀ x y : EuclideanSpace ℝ (Fin n), innerCLM x y = ⟪x, y⟫_ℝ :=
      fun _ _ => rfl
    have h_fderiv1 :
        fderiv ℝ (cirKernelEuclid n hn σ ybar) =
          fun x : EuclideanSpace ℝ (Fin n) =>
            ((ybar - ‖x‖ ^ 2) / K) • ℓ - ((2 * ℓ x) / K) • innerCLM x := by
      ext x z
      have h_sub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => ybar - ‖w‖ ^ 2)
          (-(2 • innerCLM x)) x := by
        have hns := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg).const_add ybar
        refine (hns.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [sub_eq_add_neg])).congr_fderiv ?_
        ext w
        simp [hinnerCLM_apply]
      have h_mul := (h_sub.mul ℓ.hasFDerivAt).const_mul (K⁻¹)
      have h_mul' :
          fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) => K⁻¹ * ((ybar - ‖w‖ ^ 2) * ℓ w)) x =
            K⁻¹ • ((ybar - ‖x‖ ^ 2) • ℓ + ℓ x • -(2 • innerCLM x)) :=
        h_mul.fderiv
      have h_eq : cirKernelEuclid n hn σ ybar =
          fun w : EuclideanSpace ℝ (Fin n) => K⁻¹ * ((ybar - ‖w‖ ^ 2) * ℓ w) := by
        ext w
        unfold cirKernelEuclid K
        rw [hℓ_apply w, div_eq_inv_mul]
      rw [h_eq, h_mul']
      simp [hinnerCLM_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    have h_coeff1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => (ybar - ‖x‖ ^ 2) / K)
        ((-2 / K) • innerCLM p) p := by
      have hns := (((hasStrictFDerivAt_norm_sq p).hasFDerivAt.neg).const_add ybar).const_mul (K⁻¹)
      refine (hns.congr_of_eventuallyEq (Eventually.of_forall fun w => by dsimp; ring)).congr_fderiv ?_
      ext w
      simp [hinnerCLM_apply, div_eq_mul_inv]
      ring
    have h_coeff2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => (2 * ℓ x) / K)
        ((2 / K) • ℓ) p :=
      (ℓ.hasFDerivAt.const_mul (2 / K)).congr_of_eventuallyEq (Eventually.of_forall fun w => by dsimp; ring)
    have h_term1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => ((ybar - ‖x‖ ^ 2) / K) • ℓ)
        (((-2 / K) • innerCLM p).smulRight ℓ) p :=
      h_coeff1.smul_const ℓ
    have h_term2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => ((2 * ℓ x) / K) • innerCLM x)
        (((2 * ℓ p) / K) • innerCLM + ((2 / K) • ℓ).smulRight (innerCLM p)) p :=
      h_coeff2.smul innerCLM.hasFDerivAt
    have h_fderiv2 :
        fderiv ℝ (fderiv ℝ (cirKernelEuclid n hn σ ybar)) p =
          (((-2 / K) • innerCLM p).smulRight ℓ) -
            (((2 * ℓ p) / K) • innerCLM + ((2 / K) • ℓ).smulRight (innerCLM p)) := by
      have hsub : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) =>
          ((ybar - ‖x‖ ^ 2) / K) • ℓ - ((2 * ℓ x) / K) • innerCLM x) p =
          (((-2 / K) • innerCLM p).smulRight ℓ) -
            (((2 * ℓ p) / K) • innerCLM + ((2 / K) • ℓ).smulRight (innerCLM p)) :=
        (h_term1.sub h_term2).fderiv
      rw [h_fderiv1, hsub]
    have h_each : ∀ i : Fin n,
        iteratedFDeriv ℝ 2 (cirKernelEuclid n hn σ ybar) p ![b i, b i] =
          -(4 / K) * ⟪b i, p⟫_ℝ * ⟪b i₀, b i⟫_ℝ - ((2 * p i₀) / K) := by
      intro i
      rw [iteratedFDeriv_two_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h_fderiv2, sub_apply, add_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply, hinnerCLM_apply, smul_eq_mul, hℓ_apply p]
      have hbi : ⟪b i, b i⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
      have hsym : ⟪p, b i⟫_ℝ = ⟪b i, p⟫_ℝ := real_inner_comm (b i) p
      have hbi0 : ℓ (b i) = ⟪b i₀, b i⟫_ℝ := rfl
      rw [hbi, hsym, hbi0]
      ring
    simp_rw [h_each, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsum_cross : (∑ i : Fin n, -(4 / K) * ⟪b i, p⟫_ℝ * ⟪b i₀, b i⟫_ℝ) =
        -(4 / K) * p i₀ := by
      have hite : ∀ i : Fin n, ⟪b i₀, b i⟫_ℝ = if i = i₀ then 1 else 0 := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          simp [b.orthonormal.1 i₀]
        · simp [hi, b.orthonormal.2 (Ne.symm hi)]
      simp_rw [hite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      change -(4 / K) * ℓ p = -(4 / K) * p i₀
      rw [hℓ_apply p]
    rw [hsum_cross]
    dsimp only [K]
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    field_simp
    ring
  exact ⟨h_bd_pi, h_bd_eu, h_deriv0, h_coord_pde, h_eu_pde⟩

end Proposition6

/-! ### Part 2: Proposition 7 — Exact CIR Formula & Kurtosis Sufficient Statistic -/

section Proposition7

/-- Conditional expected slope `E[∂m_1 / ∂p_0 | ‖p‖^2 = y]` averaged over the conditional
single-product marginal distribution `priceChangeMeasure n y`:
`∫ x, (ybar - y - 2 * x^2) / ((n + 2) * σ^2) ∂priceChangeMeasure n y`. -/
def cirConditionalSlope (n : ℕ) (σ ybar y : ℝ) : ℝ :=
  ∫ x : ℝ, (ybar - y - 2 * x ^ 2) / (((n : ℝ) + 2) * σ ^ 2) ∂priceChangeMeasure n y

/-- Exact first-order Cumulative Impulse Response `CIR'(0)` obtained by integrating
`cirConditionalSlope n σ ybar y` against the stationary radial density `stationaryDensity n ybar`:
`CIR'(0) = ∫ y in 0..ybar, cirConditionalSlope n σ ybar y * stationaryDensity n ybar y`. -/
def cirExact (n : ℕ) (σ ybar : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..ybar, cirConditionalSlope n σ ybar y * stationaryDensity n ybar y

/-- Theoretical ratio `n / (2 * (n + 2) * N_a)` expressing `CIR'(0)` in terms of `(n, N_a)`. -/
def cirRatio (n : ℕ) (N_a : ℝ) : ℝ :=
  (n : ℝ) / (2 * ((n : ℝ) + 2) * N_a)

lemma intervalIntegrable_arcsin_moment_zero :
    IntervalIntegrable (fun u : ℝ => (1 - u ^ 2) ^ (-1 / 2 : ℝ)) volume (-1) 1 := by
  have hcont : ContinuousOn Real.arcsin (uIcc (-1 : ℝ) 1) := Real.continuous_arcsin.continuousOn
  refine intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont ?_ ?_
  · intro u hu
    rw [min_eq_left (by norm_num : (-1 : ℝ) ≤ 1), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    have hd := Real.hasDerivAt_arcsin hu.1.ne' hu.2.ne
    have hsub : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    refine hd.congr_deriv ?_
    rw [div_eq_mul_inv, one_mul, Real.sqrt_eq_rpow, ← Real.rpow_neg hsub.le, ← neg_div]
  · intro u hu
    rw [min_eq_left (by norm_num : (-1 : ℝ) ≤ 1), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    exact Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _

lemma intervalIntegrable_arcsin_moment_two :
    IntervalIntegrable (fun u : ℝ => u ^ 2 * (1 - u ^ 2) ^ (-1 / 2 : ℝ)) volume (-1) 1 := by
  let F : ℝ → ℝ := fun u => (Real.arcsin u - u * Real.sqrt (1 - u ^ 2)) / 2
  have hcont : ContinuousOn F (uIcc (-1 : ℝ) 1) :=
    ((Real.continuous_arcsin.sub
      (continuous_id.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))))
      |>.div_const 2).continuousOn
  refine intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont ?_ ?_
  · intro u hu
    rw [min_eq_left (by norm_num : (-1 : ℝ) ≤ 1), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    have hsub : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hsq_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr hsub
    have ha : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - u ^ 2)) u :=
      Real.hasDerivAt_arcsin hu.1.ne' hu.2.ne
    have hinner : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * u) u := by
      have hp := (hasDerivAt_pow 2 u).neg.const_add 1
      refine (hp.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [sub_eq_add_neg])).congr_deriv ?_
      ring
    have hsqrt := hinner.sqrt hsub.ne'
    have hprod := (hasDerivAt_id u).mul hsqrt
    have hF := (ha.sub hprod).div_const 2
    refine (hF.congr_of_eventuallyEq (Eventually.of_forall fun t => by dsimp [F])).congr_deriv ?_
    have hrpow : (1 - u ^ 2) ^ (-1 / 2 : ℝ) = (Real.sqrt (1 - u ^ 2))⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hsub.le, ← Real.sqrt_eq_rpow]
    rw [hrpow]
    have hsq_ne : Real.sqrt (1 - u ^ 2) ≠ 0 := hsq_pos.ne'
    field_simp [hsq_ne]
    rw [Real.sq_sqrt hsub.le]
    simp only [id_eq]
    ring
  · intro u hu
    rw [min_eq_left (by norm_num : (-1 : ℝ) ≤ 1), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    exact mul_nonneg (sq_nonneg u) (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _)

lemma priceChangeDensity_intervalIntegrable {n : ℕ} (hn2 : 2 ≤ n) {y : ℝ} (hy : 0 < y) :
    IntervalIntegrable (priceChangeDensity n y) volume (-Real.sqrt y) (Real.sqrt y) := by
  by_cases h2 : n = 2
  · subst h2
    have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
    have hsqrt_ne : Real.sqrt y ≠ 0 := hsqrt_pos.ne'
    have hcomp := intervalIntegrable_arcsin_moment_zero.comp_mul_right (c := (Real.sqrt y)⁻¹)
    rw [div_inv_eq_mul, div_inv_eq_mul, neg_one_mul, one_mul] at hcomp
    have hmul := hcomp.const_mul (priceChangeNormConst 2 y)
    refine hmul.congr (fun x _ => ?_)
    unfold priceChangeDensity
    have hdiv : (x * (Real.sqrt y)⁻¹) ^ 2 = x ^ 2 / y := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hy.le, div_eq_mul_inv]
    rw [show (((2 : ℕ) : ℝ) - 3) / 2 = -1 / 2 by norm_num, hdiv]
  · have hn3 : 3 ≤ n := by omega
    have hcont : Continuous (priceChangeDensity n y) := by
      unfold priceChangeDensity
      refine continuous_const.mul ?_
      exact (continuous_const.sub ((continuous_pow 2).div_const y)).rpow_const fun _ => by
        right
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        linarith
    exact hcont.intervalIntegrable _ _

lemma sq_mul_priceChangeDensity_intervalIntegrable {n : ℕ} (hn2 : 2 ≤ n) {y : ℝ} (hy : 0 < y) :
    IntervalIntegrable (fun x : ℝ => x ^ 2 * priceChangeDensity n y x)
      volume (-Real.sqrt y) (Real.sqrt y) := by
  by_cases h2 : n = 2
  · subst h2
    have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
    have hsqrt_ne : Real.sqrt y ≠ 0 := hsqrt_pos.ne'
    have hcomp := intervalIntegrable_arcsin_moment_two.comp_mul_right (c := (Real.sqrt y)⁻¹)
    rw [div_inv_eq_mul, div_inv_eq_mul, neg_one_mul, one_mul] at hcomp
    have hmul := hcomp.const_mul (y * priceChangeNormConst 2 y)
    refine hmul.congr (fun x _ => ?_)
    unfold priceChangeDensity
    have hdiv : (x * (Real.sqrt y)⁻¹) ^ 2 = x ^ 2 / y := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hy.le, div_eq_mul_inv]
    rw [show (((2 : ℕ) : ℝ) - 3) / 2 = -1 / 2 by norm_num, hdiv]
    field_simp [hy.ne']
  · have hn3 : 3 ≤ n := by omega
    have hcont : Continuous (fun x : ℝ => x ^ 2 * priceChangeDensity n y x) := by
      refine (continuous_pow 2).mul ?_
      unfold priceChangeDensity
      refine continuous_const.mul ?_
      exact (continuous_const.sub ((continuous_pow 2).div_const y)).rpow_const fun _ => by
        right
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        linarith
    exact hcont.intervalIntegrable _ _

lemma cirConditionalSlope_eq (n : ℕ) (hn : 1 ≤ n) {σ ybar y : ℝ}
    (hy : 0 < y) :
    cirConditionalSlope n σ ybar y =
      (ybar - (((n : ℝ) + 2) / (n : ℝ)) * y) / (((n : ℝ) + 2) * σ ^ 2) := by
  unfold cirConditionalSlope
  rw [integral_priceChangeMeasure n hn hy]
  by_cases h1 : n = 1
  · subst h1
    simp only [↓reduceIte, even_two, Even.neg_pow, Real.sq_sqrt hy.le, Nat.cast_one]
    ring
  · simp only [h1, ↓reduceIte]
    have hn2 : 2 ≤ n := by omega
    let K : ℝ := ((n : ℝ) + 2) * σ ^ 2
    have hfun : (fun x : ℝ =>
        ((ybar - y - 2 * x ^ 2) / K) * priceChangeDensity n y x) =
        fun x : ℝ =>
          ((ybar - y) / K) * priceChangeDensity n y x -
            (2 / K) * (x ^ 2 * priceChangeDensity n y x) := by
      ext x
      ring
    rw [hfun,
      intervalIntegral.integral_sub
        ((priceChangeDensity_intervalIntegrable hn2 hy).const_mul _)
        ((sq_mul_priceChangeDensity_intervalIntegrable hn2 hy).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      (price_change_density_integrates_one n hn hy).2 hn2,
      (price_change_second_moment n hn hy).2 hn2]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    dsimp only [K]
    field_simp [hn_ne]
    ring

/-- **Proposition 7(a)**: **Exact Cumulative Impulse Response Formula**.
Integrating the conditional expected response against the stationary radial density yields
`CIR'(0) = ybar / (2 * (n + 2) * σ^2) = n / (2 * (n + 2) * N_a)`. -/
theorem cir_exact_formula (n : ℕ) (hn : 1 ≤ n) {σ ybar : ℝ}
    (hσ : 0 < σ) (hybar : 0 < ybar) :
    cirExact n σ ybar = ybar / (2 * ((n : ℝ) + 2) * σ ^ 2) ∧
      cirExact n σ ybar = cirRatio n (adjustmentFrequency n σ ybar) := by
  have hcongr : ∀ᵐ y ∂volume, y ∈ Set.uIoc 0 ybar →
      cirConditionalSlope n σ ybar y * stationaryDensity n ybar y =
        (ybar / (((n : ℝ) + 2) * σ ^ 2)) * stationaryDensity n ybar y -
          (1 / ((n : ℝ) * σ ^ 2)) * (y * stationaryDensity n ybar y) := by
    refine ae_of_all _ fun y hy => ?_
    rw [Set.uIoc_of_le hybar.le] at hy
    rw [cirConditionalSlope_eq n hn hy.1]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    have hσ2_ne : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    field_simp
  have h1 : IntervalIntegrable (stationaryDensity n ybar) volume 0 ybar :=
    (stationary_density_integrates_one n hn hybar).1
  have h2 : IntervalIntegrable (fun y : ℝ => y * stationaryDensity n ybar y) volume 0 ybar :=
    (stationary_expected_sq_gap n hn hybar).1
  have hint1 := (stationary_density_integrates_one n hn hybar).2
  have hint2 := (stationary_expected_sq_gap n hn hybar).2
  have h_eval : cirExact n σ ybar = ybar / (2 * ((n : ℝ) + 2) * σ ^ 2) := by
    unfold cirExact
    rw [intervalIntegral.integral_congr_ae hcongr,
      intervalIntegral.integral_sub (h1.const_mul _) (h2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hint1, hint2]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    have hσ2_ne : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    field_simp
    ring
  refine ⟨h_eval, ?_⟩
  rw [h_eval]
  unfold cirRatio adjustmentFrequency
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
  have hσ2_ne : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  field_simp

/-- **Proposition 7(b)**: **Kurtosis Sufficient Statistic Theorem**.
For every `n ≥ 1`, `σ > 0`, and `ybar > 0` (in particular at the optimal threshold `ybar(n)`),
`CIR'(0) = Kurt(Δp_i) / (6 * N_a(n))`, equivalently `6 * N_a(n) * CIR'(0) = Kurt(Δp_i)`. -/
theorem cir_kurtosis_sufficient_statistic (n : ℕ) (hn : 1 ≤ n) {σ ybar : ℝ}
    (hσ : 0 < σ) (hybar : 0 < ybar) :
    cirExact n σ ybar =
        priceChangeKurtosis n ybar / (6 * adjustmentFrequency n σ ybar) ∧
      6 * adjustmentFrequency n σ ybar * cirExact n σ ybar =
        priceChangeKurtosis n ybar := by
  have hcir := (cir_exact_formula n hn hσ hybar).2
  have hkurt := price_change_kurtosis n hn hybar
  have hna_pos : 0 < adjustmentFrequency n σ ybar := by
    unfold adjustmentFrequency
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hna_ne : adjustmentFrequency n σ ybar ≠ 0 := hna_pos.ne'
  have hdiv : cirExact n σ ybar =
      priceChangeKurtosis n ybar / (6 * adjustmentFrequency n σ ybar) := by
    rw [hcir, hkurt]
    unfold cirRatio
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨hdiv, ?_⟩
  rw [hdiv]
  field_simp

/-- **Proposition 7(c)** (Fixed Frequency Comparative Statics & Limits):
Holding adjustment frequency `N_a > 0` fixed:
1. `CIR'(0)` is strictly increasing in `n`;
2. Golosov–Lucas (`n = 1`) boundary: `CIR'(0) = 1 / (6 * N_a)`;
3. Deterministic Taylor limit (`n → ∞`): `CIR'(0) → 1 / (2 * N_a)`
   (three times the Golosov–Lucas real effect and half of Calvo's `1 / N_a`). -/
theorem cir_comparative_statics_and_limits {N_a : ℝ} (hNa : 0 < N_a) :
    StrictMono (fun n : ℕ => cirRatio n N_a) ∧
      cirRatio 1 N_a = 1 / (6 * N_a) ∧
      Tendsto (fun n : ℕ => cirRatio n N_a) atTop (𝓝 (1 / (2 * N_a))) := by
  refine ⟨?_, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun n => ?_
    unfold cirRatio
    have h1 : (0 : ℝ) < 2 * ((n : ℝ) + 2) * N_a := by positivity
    have h2 : (0 : ℝ) < 2 * (((n + 1 : ℕ) : ℝ) + 2) * N_a := by positivity
    rw [div_lt_div_iff₀ h1 h2]
    push_cast
    nlinarith [hNa]
  · unfold cirRatio
    norm_num
  · have heq : (fun n : ℕ => cirRatio n N_a) =
        fun n : ℕ => 1 / (2 * N_a) - 1 / (((n : ℝ) + 2) * N_a) := by
      ext n
      unfold cirRatio
      have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hNa.ne']
      ring
    rw [heq]
    have hdiv : Tendsto (fun n : ℕ => (1 : ℝ) / (((n : ℝ) + 2) * N_a)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds).atTop_mul_const hNa)
    simpa using (tendsto_const_nhds (x := 1 / (2 * N_a))).sub hdiv

theorem cir_strictMono {N_a : ℝ} (hNa : 0 < N_a) :
    StrictMono (fun n : ℕ => cirRatio n N_a) :=
  (cir_comparative_statics_and_limits hNa).1

theorem cir_golosov_lucas_limit {N_a : ℝ} (hNa : 0 < N_a) :
    cirRatio 1 N_a = 1 / (6 * N_a) :=
  (cir_comparative_statics_and_limits hNa).2.1

theorem cir_tendsto_taylor_limit {N_a : ℝ} (hNa : 0 < N_a) :
    Tendsto (fun n : ℕ => cirRatio n N_a) atTop (𝓝 (1 / (2 * N_a))) :=
  (cir_comparative_statics_and_limits hNa).2.2

end Proposition7

/-! ### Part 3: Concrete Parametric Witnesses Across All Propositions -/

section ConcreteWitnesses

/-- **Concrete Parametric Witness Theorem** demonstrating joint satisfiability of all hypotheses
across Propositions 1–7 on explicit calibrated economies:
1. **Golosov–Lucas (`n = 1, B = 2, σ = 1, ψ = 1/3`)**:
   `ybar = 1`, `c* = 2/3`, `N_a = 1`, `Var(τ) = 2/3`, `CV^2 = 2/3`, `Kurt = 1`, `CIR'(0) = 1/6`.
2. **Two-product firm (`n = 2, B = 2, σ = 1, ψ = 1/2`)**:
   `ybar = √2`, `E[y] = √2 / 4`, `CV^2 = 1/2`, `Kurt = 3/2`, `CIR'(0) = 1 / (4 * N_a)`.
3. **Four-product firm (`n = 4, B = 3, σ = 1, ψ = 1/2`)**:
   `ybar = √2`, `E[y] = √2 / 3`, `CV^2 = 1/3`, `Kurt = 2`, `CIR'(0) = 1 / (3 * N_a)`.
4. **Discounted economy (`r = 1, n = 2, B = 2, σ = 1, ψ = 1`)**:
   unique smooth-pasting free boundary `ybar_r > 0` satisfying QVI and globally convergent series ODE. -/
theorem alvarez_lippi_concrete_witness :
    -- Witness 1: Golosov-Lucas (n = 1, B = 2, σ = 1, ψ = 1/3)
    (ergodicThreshold 1 2 1 (1 / 3) = 1 ∧
      ergodicCost 1 2 1 = 2 / 3 ∧
      adjustmentFrequency 1 1 1 = 1 ∧
      durationCVSq 1 1 1 = 2 / 3 ∧
      priceChangeKurtosis 1 1 = 1 ∧
      cirExact 1 1 1 = 1 / 6) ∧
    -- Witness 2: Two-product economy (n = 2, B = 2, σ = 1, ψ = 1/2)
    (ergodicThreshold 2 2 1 (1 / 2) = Real.sqrt 2 ∧
      (∫ y in (0 : ℝ)..Real.sqrt 2, y * stationaryDensity 2 (Real.sqrt 2) y) = Real.sqrt 2 / 4 ∧
      durationCVSq 2 1 (Real.sqrt 2) = 1 / 2 ∧
      priceChangeKurtosis 2 (Real.sqrt 2) = 3 / 2 ∧
      6 * adjustmentFrequency 2 1 (Real.sqrt 2) * cirExact 2 1 (Real.sqrt 2) = 3 / 2) ∧
    -- Witness 3: Four-product economy (n = 4, B = 3, σ = 1, ψ = 1/2)
    (ergodicThreshold 4 3 1 (1 / 2) = Real.sqrt 2 ∧
      (∫ y in (0 : ℝ)..Real.sqrt 2, y * stationaryDensity 4 (Real.sqrt 2) y) = Real.sqrt 2 / 3 ∧
      durationCVSq 4 1 (Real.sqrt 2) = 1 / 3 ∧
      priceChangeKurtosis 4 (Real.sqrt 2) = 2 ∧
      6 * adjustmentFrequency 4 1 (Real.sqrt 2) * cirExact 4 1 (Real.sqrt 2) = 2) ∧
    -- Witness 4: Discounted economy (r = 1, n = 2, B = 2, σ = 1, ψ = 1)
    (0 < discountedThreshold 2 2 1 1 1 ∧
      freeBoundaryGap 2 2 1 1 (discountedThreshold 2 2 1 1 1) = 1 ∧
      (∃ v₀ : ℝ,
        discountedValue 2 2 1 1 v₀ (discountedThreshold 2 2 1 1 1) = v₀ + 1 ∧
        deriv (discountedValue 2 2 1 1 v₀) (discountedThreshold 2 2 1 1 1) = 0)) := by
  -- Witness 1 proofs
  have hw1_ybar : ergodicThreshold 1 2 1 (1 / 3) = 1 := by
    unfold ergodicThreshold
    norm_num
  have hw1_cstar : ergodicCost 1 2 1 = 2 / 3 := by
    unfold ergodicCost
    norm_num
  have hw1_na : adjustmentFrequency 1 1 1 = 1 := by
    unfold adjustmentFrequency
    norm_num
  have hw1_cv : durationCVSq 1 1 1 = 2 / 3 := by
    rw [(duration_variance_and_cv 1 (by norm_num) one_pos one_pos).2.1]
    norm_num
  have hw1_kurt : priceChangeKurtosis 1 1 = 1 := by
    rw [price_change_kurtosis 1 (by norm_num) one_pos]
    norm_num
  have hw1_cir : cirExact 1 1 1 = 1 / 6 := by
    rw [(cir_exact_formula 1 (by norm_num) one_pos one_pos).1]
    norm_num
  -- Witness 2 proofs
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hw2_ybar : ergodicThreshold 2 2 1 (1 / 2) = Real.sqrt 2 := by
    unfold ergodicThreshold
    norm_num
  have hw2_ey :
      (∫ y in (0 : ℝ)..Real.sqrt 2, y * stationaryDensity 2 (Real.sqrt 2) y) = Real.sqrt 2 / 4 := by
    rw [(stationary_expected_sq_gap 2 (by norm_num) hsqrt2_pos).2]
    ring
  have hw2_cv : durationCVSq 2 1 (Real.sqrt 2) = 1 / 2 := by
    rw [(duration_variance_and_cv 2 (by norm_num) one_pos hsqrt2_pos).2.1]
    norm_num
  have hw2_kurt : priceChangeKurtosis 2 (Real.sqrt 2) = 3 / 2 := by
    rw [price_change_kurtosis 2 (by norm_num) hsqrt2_pos]
    norm_num
  have hw2_suff : 6 * adjustmentFrequency 2 1 (Real.sqrt 2) * cirExact 2 1 (Real.sqrt 2) = 3 / 2 := by
    rw [(cir_kurtosis_sufficient_statistic 2 (by norm_num) one_pos hsqrt2_pos).2, hw2_kurt]
  -- Witness 3 proofs
  have hw3_ybar : ergodicThreshold 4 3 1 (1 / 2) = Real.sqrt 2 := by
    unfold ergodicThreshold
    norm_num
  have hw3_ey :
      (∫ y in (0 : ℝ)..Real.sqrt 2, y * stationaryDensity 4 (Real.sqrt 2) y) = Real.sqrt 2 / 3 := by
    rw [(stationary_expected_sq_gap 4 (by norm_num) hsqrt2_pos).2]
    ring
  have hw3_cv : durationCVSq 4 1 (Real.sqrt 2) = 1 / 3 := by
    rw [(duration_variance_and_cv 4 (by norm_num) one_pos hsqrt2_pos).2.1]
    norm_num
  have hw3_kurt : priceChangeKurtosis 4 (Real.sqrt 2) = 2 := by
    rw [price_change_kurtosis 4 (by norm_num) hsqrt2_pos]
    norm_num
  have hw3_suff : 6 * adjustmentFrequency 4 1 (Real.sqrt 2) * cirExact 4 1 (Real.sqrt 2) = 2 := by
    rw [(cir_kurtosis_sufficient_statistic 4 (by norm_num) one_pos hsqrt2_pos).2, hw3_kurt]
  -- Witness 4 proofs
  have hw4_sp := discountedThreshold_spec 2 (by norm_num) (B := 2) (σ := 1) (ψ := 1) (r := 1)
    two_pos one_pos one_pos one_pos
  have hw4_exists := discounted_smooth_pasting_exists_unique 2 (by norm_num)
    (B := 2) (σ := 1) (ψ := 1) (r := 1) two_pos one_pos one_pos one_pos
  rcases hw4_exists with ⟨ybarr, hybarr_prop, _⟩
  have hybarr_pos : 0 < ybarr := hybarr_prop.1
  have hybarr_gap : freeBoundaryGap 2 2 1 1 ybarr = 1 := hybarr_prop.2.1
  have hmono := freeBoundaryGap_strictMonoOn 2 (by norm_num)
    (B := 2) (σ := 1) (r := 1) two_pos one_pos one_pos
  have hybarr_eq : discountedThreshold 2 2 1 1 1 = ybarr :=
    hmono.injOn hw4_sp.1.le hybarr_pos.le (hw4_sp.2.trans hybarr_gap.symm)
  have hw4_val : ∃ v₀ : ℝ,
      discountedValue 2 2 1 1 v₀ (discountedThreshold 2 2 1 1 1) = v₀ + 1 ∧
      deriv (discountedValue 2 2 1 1 v₀) (discountedThreshold 2 2 1 1 1) = 0 := by
    rw [hybarr_eq]
    have hrest := hybarr_prop.2.2
    dsimp only at hrest
    exact ⟨_, hrest.1, hrest.2.1⟩
  exact ⟨⟨hw1_ybar, hw1_cstar, hw1_na, hw1_cv, hw1_kurt, hw1_cir⟩,
    ⟨hw2_ybar, hw2_ey, hw2_cv, hw2_kurt, hw2_suff⟩,
    ⟨hw3_ybar, hw3_ey, hw3_cv, hw3_kurt, hw3_suff⟩,
    ⟨hw4_sp.1, hw4_sp.2, hw4_val⟩⟩

end ConcreteWitnesses

end AlvarezLippiMenuCost
