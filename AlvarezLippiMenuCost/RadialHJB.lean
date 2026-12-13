/-
Copyright (c) 2026 Alvarez-Lippi 2014 Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Radial HJB Reduction & Free-Boundary Solutions (Propositions 1–2)

Formalization of Propositions 1 and 2 of Alvarez & Lippi (2014),
"Price Setting with Menu Cost for Multiproduct Firms" (*Econometrica* 82(1): 89–135):

- `radial_laplacian_formula` / `radial_laplacian_formula_pi`:
  Exact `O(n)` radial Laplacian identity
  `Δ(v(‖p‖^2)) = 4 * ‖p‖^2 * v''(‖p‖^2) + 2 * n * v'(‖p‖^2)`
  both on `EuclideanSpace ℝ (Fin n)` (via `InnerProductSpace.Laplacian`) and on `Fin n → ℝ`
  (via coordinate second derivatives).
- `ergodic_hjb_solution`, `optimal_threshold_formula`, `qvi_verification`,
  `ergodic_comparative_statics` (**Proposition 1**):
  Exact closed-form ergodic (`r → 0`) value function, value matching, smooth pasting,
  QVI verification, global optimality over all candidate thresholds `y_cand > 0`, and
  comparative statics in `(n, ψ, σ, B)`.
- `discounted_hjb_power_series`, `discounted_smooth_pasting_exists_unique`,
  `discounted_threshold_tendsto_ergodic` (**Proposition 2**):
  Globally convergent power-series solution for the discounted (`r > 0`) radial HJB ODE,
  term-by-term ODE verification, existence and uniqueness of the smooth-pasting
  free boundary `ybar_r(n)` for all `r > 0`, and convergence `ybar_r(n) → ybar(n)` as `r → 0^+`.
-/

noncomputable section

open scoped Real Topology InnerProductSpace Laplacian
open Filter Set Finset

namespace AlvarezLippiMenuCost

/-! ### Part 1: Exact `O(n)` Radial Laplacian Identity -/

section RadialLaplacian

/-- Squared Euclidean norm on `Fin n → ℝ`. -/
def sqNorm (n : ℕ) (p : Fin n → ℝ) : ℝ := ∑ i : Fin n, (p i) ^ 2

@[simp]
lemma sqNorm_toLp (n : ℕ) (p : Fin n → ℝ) :
    ‖WithLp.toLp 2 p‖ ^ 2 = sqNorm n p := by
  simp [EuclideanSpace.real_norm_sq_eq, sqNorm]

@[simp]
lemma sqNorm_ofLp (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    sqNorm n (WithLp.ofLp p) = ‖p‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, sqNorm]

/-- Coordinate Laplacian (trace of the Hessian) on `Fin n → ℝ`. -/
def coordLaplacian {n : ℕ} (f : (Fin n → ℝ) → ℝ) (p : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, iteratedDeriv 2 (fun t : ℝ => f (Function.update p i t)) (p i)

/-- **O(n) Radial Laplacian Identity** on `EuclideanSpace ℝ (Fin n)` using
`InnerProductSpace.Laplacian`: for a radial function `p ↦ v (‖p‖ ^ 2)` where `v`
has derivative `v'` near `‖p‖ ^ 2` and `v'` has derivative `v'' (‖p‖ ^ 2)` at `‖p‖ ^ 2`,
`Δ (fun x => v (‖x‖ ^ 2)) p = 4 * ‖p‖ ^ 2 * v'' (‖p‖ ^ 2) + 2 * n * v' (‖p‖ ^ 2)`. -/
theorem radial_laplacian_formula {n : ℕ} {v v' v'' : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin n)}
    (hv : ∀ᶠ y in 𝓝 (‖p‖ ^ 2), HasDerivAt v (v' y) y)
    (hv' : HasDerivAt v' (v'' (‖p‖ ^ 2)) (‖p‖ ^ 2)) :
    Δ (fun x : EuclideanSpace ℝ (Fin n) => v (‖x‖ ^ 2)) p =
      4 * ‖p‖ ^ 2 * v'' (‖p‖ ^ 2) + 2 * (n : ℝ) * v' (‖p‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  let innerCLM :
      EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    { toFun := fun x => innerSL ℝ x
      map_add' := fun x y => map_add (innerSL ℝ) x y
      map_smul' := fun c x => by
        ext z
        simp
      cont := (innerSL ℝ).continuous }
  have hinnerCLM_apply : ∀ x y : EuclideanSpace ℝ (Fin n), innerCLM x y = ⟪x, y⟫_ℝ :=
    fun _ _ => rfl
  have hcont_normSq : Continuous (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ 2) := by
    fun_prop
  have hnhds : ∀ᶠ x in 𝓝 p, HasDerivAt v (v' (‖x‖ ^ 2)) (‖x‖ ^ 2) :=
    hcont_normSq.continuousAt.eventually hv
  have hfderiv_eq :
      fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => v (‖x‖ ^ 2)) =ᶠ[𝓝 p]
        fun x : EuclideanSpace ℝ (Fin n) => (2 * v' (‖x‖ ^ 2)) • innerCLM x := by
    filter_upwards [hnhds] with x hx
    have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => v (‖z‖ ^ 2))
        (v' (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x :=
      hx.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    rw [hcomp.fderiv]
    ext z
    simp [hinnerCLM_apply, smul_eq_mul]
    ring
  have h_coeff : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => 2 * v' (‖x‖ ^ 2))
      ((4 * v'' (‖p‖ ^ 2)) • innerCLM p) p := by
    have hv'_normSq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => v' (‖x‖ ^ 2))
        (v'' (‖p‖ ^ 2) • (2 • innerSL ℝ p)) p :=
      hv'.comp_hasFDerivAt p (hasStrictFDerivAt_norm_sq p).hasFDerivAt
    have hmul := hv'_normSq.const_mul (2 : ℝ)
    convert hmul using 1
    ext z
    simp [hinnerCLM_apply, smul_eq_mul]
    ring
  have h_inner : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => innerCLM x) innerCLM p :=
    innerCLM.hasFDerivAt
  have h_second : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin n) => (2 * v' (‖x‖ ^ 2)) • innerCLM x)
      ((2 * v' (‖p‖ ^ 2)) • innerCLM +
        ((4 * v'' (‖p‖ ^ 2)) • innerCLM p).smulRight (innerCLM p)) p :=
    h_coeff.smul h_inner
  have h_fderiv2 :
      fderiv ℝ (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => v (‖x‖ ^ 2))) p =
        (2 * v' (‖p‖ ^ 2)) • innerCLM +
          ((4 * v'' (‖p‖ ^ 2)) • innerCLM p).smulRight (innerCLM p) := by
    rw [EventuallyEq.fderiv_eq hfderiv_eq, h_second.fderiv]
  have h_term : ∀ i : Fin n,
      iteratedFDeriv ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) => v (‖x‖ ^ 2)) p ![b i, b i] =
        2 * v' (‖p‖ ^ 2) + 4 * v'' (‖p‖ ^ 2) * ‖⟪b i, p⟫_ℝ‖ ^ 2 := by
    intro i
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h_fderiv2, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, hinnerCLM_apply, smul_eq_mul]
    have hbi : ⟪b i, b i⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    have hsym : ⟪p, b i⟫_ℝ = ⟪b i, p⟫_ℝ := real_inner_comm (b i) p
    rw [hbi, hsym, Real.norm_eq_abs, sq_abs]
    ring
  simp_rw [h_term, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, b.sum_sq_norm_inner_right p]
  ring

/-- `ContDiffAt ℝ 2` version of `radial_laplacian_formula` on `EuclideanSpace ℝ (Fin n)`. -/
theorem radial_laplacian_formula_contDiff {n : ℕ} {v : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} (hv : ContDiffAt ℝ 2 v (‖p‖ ^ 2)) :
    Δ (fun x : EuclideanSpace ℝ (Fin n) => v (‖x‖ ^ 2)) p =
      4 * ‖p‖ ^ 2 * iteratedDeriv 2 v (‖p‖ ^ 2) + 2 * (n : ℝ) * deriv v (‖p‖ ^ 2) := by
  have hv_ev : ∀ᶠ y in 𝓝 (‖p‖ ^ 2), ContDiffAt ℝ 2 v y :=
    hv.eventually (by norm_num)
  have hv_has : ∀ᶠ y in 𝓝 (‖p‖ ^ 2), HasDerivAt v (deriv v y) y :=
    hv_ev.mono fun y hy => (hy.differentiableAt (by norm_num)).hasDerivAt
  have hv' : DifferentiableAt ℝ (deriv v) (‖p‖ ^ 2) := by
    have h1 : ContDiffAt ℝ 1 (deriv v) (‖p‖ ^ 2) :=
      hv.derivWithin (m := 1) (by norm_num)
    exact h1.differentiableAt (by norm_num)
  have h2 : iteratedDeriv 2 v (‖p‖ ^ 2) = deriv (deriv v) (‖p‖ ^ 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2]
  exact radial_laplacian_formula hv_has hv'.hasDerivAt

/-- **O(n) Radial Laplacian Identity** on `Fin n → ℝ` via the coordinate Laplacian
(sum of second partial derivatives). -/
theorem radial_laplacian_formula_pi {n : ℕ} {v v' v'' : ℝ → ℝ} {p : Fin n → ℝ}
    (hv : ∀ᶠ y in 𝓝 (sqNorm n p), HasDerivAt v (v' y) y)
    (hv' : ∀ᶠ y in 𝓝 (sqNorm n p), HasDerivAt v' (v'' y) y) :
    coordLaplacian (fun x : Fin n → ℝ => v (sqNorm n x)) p =
      4 * sqNorm n p * v'' (sqNorm n p) + 2 * (n : ℝ) * v' (sqNorm n p) := by
  unfold coordLaplacian
  have h_each : ∀ i : Fin n,
      iteratedDeriv 2 (fun t : ℝ => v (sqNorm n (Function.update p i t))) (p i) =
        2 * v' (sqNorm n p) + 4 * (p i) ^ 2 * v'' (sqNorm n p) := by
    intro i
    let rest : ℝ := ∑ j ∈ Finset.univ.erase i, (p j) ^ 2
    have hsq_update : ∀ t : ℝ, sqNorm n (Function.update p i t) = rest + t ^ 2 := by
      intro t
      unfold sqNorm
      rw [← Finset.add_sum_erase Finset.univ (fun j => (Function.update p i t j) ^ 2)
        (Finset.mem_univ i), Function.update_self]
      have hsum : ∑ j ∈ Finset.univ.erase i, (Function.update p i t j) ^ 2 = rest := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hsum, add_comm]
    have hsq_pi : rest + (p i) ^ 2 = sqNorm n p := by
      simpa [Function.update_eq_self] using (hsq_update (p i)).symm
    have hg_cont : ContinuousAt (fun t : ℝ => rest + t ^ 2) (p i) := by fun_prop
    have h_ev1 : ∀ᶠ t in 𝓝 (p i), HasDerivAt v (v' (rest + t ^ 2)) (rest + t ^ 2) :=
      hg_cont.eventually (by simpa [hsq_pi] using hv)
    have h_ev2 : ∀ᶠ t in 𝓝 (p i), HasDerivAt v' (v'' (rest + t ^ 2)) (rest + t ^ 2) :=
      hg_cont.eventually (by simpa [hsq_pi] using hv')
    have hd1 : ∀ᶠ t in 𝓝 (p i),
        HasDerivAt (fun s : ℝ => v (sqNorm n (Function.update p i s)))
          (2 * t * v' (rest + t ^ 2)) t := by
      filter_upwards [h_ev1] with t ht
      have hinner : HasDerivAt (fun s : ℝ => rest + s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add rest
      have hcomp := ht.comp t hinner
      have hfun : (fun s : ℝ => v (sqNorm n (Function.update p i s))) =
          (v ∘ fun s : ℝ => rest + s ^ 2) := funext fun s => congrArg v (hsq_update s)
      rw [hfun]
      exact hcomp.congr_deriv (by ring)
    have hd1_deriv : deriv (fun s : ℝ => v (sqNorm n (Function.update p i s))) =ᶠ[𝓝 (p i)]
        (fun t : ℝ => 2 * t * v' (rest + t ^ 2)) :=
      hd1.mono fun t ht => ht.deriv
    have h_at : HasDerivAt (fun t : ℝ => 2 * t * v' (rest + t ^ 2))
        (2 * v' (rest + (p i) ^ 2) + 4 * (p i) ^ 2 * v'' (rest + (p i) ^ 2)) (p i) := by
      have h2t : HasDerivAt (fun t : ℝ => 2 * t) 2 (p i) := by
        simpa using (hasDerivAt_id (p i)).const_mul 2
      have hinner0 : HasDerivAt (fun s : ℝ => rest + s ^ 2) (2 * p i) (p i) := by
        simpa using (hasDerivAt_pow 2 (p i)).const_add rest
      have hv'_at : HasDerivAt v' (v'' (rest + (p i) ^ 2)) (rest + (p i) ^ 2) :=
        h_ev2.self_of_nhds
      have hcomp : HasDerivAt (fun s : ℝ => v' (rest + s ^ 2))
          (v'' (rest + (p i) ^ 2) * (2 * p i)) (p i) :=
        hv'_at.comp (p i) hinner0
      exact (h2t.mul hcomp).congr_deriv (by ring)
    rw [iteratedDeriv_succ, iteratedDeriv_one, EventuallyEq.deriv_eq hd1_deriv, h_at.deriv, hsq_pi]
  simp_rw [h_each, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul]
  rw [← Finset.mul_sum]
  unfold sqNorm
  ring

end RadialLaplacian

/-! ### Part 2: Proposition 1 — Ergodic (`r → 0`) Radial HJB, Smooth Pasting, QVI & Comparative Statics -/

section Proposition1

/-- Optimal ergodic threshold `ybar(n) = √(2 * (n + 2) * ψ * σ^2 / B)`. -/
def ergodicThreshold (n : ℕ) (B σ ψ : ℝ) : ℝ :=
  Real.sqrt (2 * ((n : ℝ) + 2) * ψ * σ ^ 2 / B)

/-- Closed-form ergodic value function on `[0, ybar]`:
`v(y) = (B * ybar / ((n + 2) * σ^2)) * y - (B / (2 * (n + 2) * σ^2)) * y^2`. -/
def ergodicValue (n : ℕ) (B σ ybar y : ℝ) : ℝ :=
  (B * ybar / (((n : ℝ) + 2) * σ ^ 2)) * y - (B / (2 * ((n : ℝ) + 2) * σ ^ 2)) * y ^ 2

/-- First derivative of `ergodicValue n B σ ybar`. -/
def ergodicValueDeriv (n : ℕ) (B σ ybar y : ℝ) : ℝ :=
  B * (ybar - y) / (((n : ℝ) + 2) * σ ^ 2)

/-- Second derivative of `ergodicValue n B σ ybar`. -/
def ergodicValueSecondDeriv (n : ℕ) (B σ : ℝ) : ℝ :=
  -(B / (((n : ℝ) + 2) * σ ^ 2))

/-- Ergodic minimal average cost `c*(n) = (n / (n + 2)) * B * ybar`. -/
def ergodicCost (n : ℕ) (B ybar : ℝ) : ℝ :=
  ((n : ℝ) / ((n : ℝ) + 2)) * B * ybar

/-- Long-run average cost for any candidate threshold `y_cand > 0`:
`c(y_cand) = n * σ^2 * ψ / y_cand + n * B * y_cand / (2 * (n + 2))`. -/
def candidateCost (n : ℕ) (B σ ψ y_cand : ℝ) : ℝ :=
  (n : ℝ) * σ ^ 2 * ψ / y_cand + (n : ℝ) * B * y_cand / (2 * ((n : ℝ) + 2))

/-- Extended QVI value function `ṽ(y) = v(y)` on `y ≤ ybar` and `ψ` on `y > ybar`. -/
def ergodicExtendedValue (n : ℕ) (B σ ψ ybar y : ℝ) : ℝ :=
  if y ≤ ybar then ergodicValue n B σ ybar y else ψ

lemma ergodicThreshold_pos (n : ℕ) {B σ ψ : ℝ} (hB : 0 < B) (hσ : 0 < σ) (hψ : 0 < ψ) :
    0 < ergodicThreshold n B σ ψ := by
  unfold ergodicThreshold
  positivity

lemma ergodicThreshold_sq (n : ℕ) {B σ ψ : ℝ} (hB : 0 < B) (hσ : 0 < σ) (hψ : 0 < ψ) :
    (ergodicThreshold n B σ ψ) ^ 2 = 2 * ((n : ℝ) + 2) * ψ * σ ^ 2 / B := by
  unfold ergodicThreshold
  exact Real.sq_sqrt (by positivity)

lemma hasDerivAt_ergodicValue (n : ℕ) (B σ ybar y : ℝ) :
    HasDerivAt (ergodicValue n B σ ybar) (ergodicValueDeriv n B σ ybar y) y := by
  unfold ergodicValue ergodicValueDeriv
  have h1 : HasDerivAt (fun t : ℝ => (B * ybar / (((n : ℝ) + 2) * σ ^ 2)) * t)
      (B * ybar / (((n : ℝ) + 2) * σ ^ 2)) y := by
    simpa using (hasDerivAt_id y).const_mul (B * ybar / (((n : ℝ) + 2) * σ ^ 2))
  have h2 : HasDerivAt (fun t : ℝ => (B / (2 * ((n : ℝ) + 2) * σ ^ 2)) * t ^ 2)
      ((B / (2 * ((n : ℝ) + 2) * σ ^ 2)) * (2 * y)) y := by
    simpa using (hasDerivAt_pow 2 y).const_mul (B / (2 * ((n : ℝ) + 2) * σ ^ 2))
  convert h1.sub h2 using 1
  by_cases hden : ((n : ℝ) + 2) * σ ^ 2 = 0
  · have hden2 : 2 * ((n : ℝ) + 2) * σ ^ 2 = 0 := by rw [mul_assoc, hden, mul_zero]
    simp [hden, hden2]
  · field_simp [hden]

lemma hasDerivAt_ergodicValueDeriv (n : ℕ) (B σ ybar y : ℝ) :
    HasDerivAt (ergodicValueDeriv n B σ ybar) (ergodicValueSecondDeriv n B σ) y := by
  unfold ergodicValueDeriv ergodicValueSecondDeriv
  have h : HasDerivAt (fun t : ℝ => (B * (ybar - t)) / (((n : ℝ) + 2) * σ ^ 2))
      ((B * (0 - 1)) / (((n : ℝ) + 2) * σ ^ 2)) y :=
    (((hasDerivAt_const y ybar).sub (hasDerivAt_id y)).const_mul B).div_const (((n : ℝ) + 2) * σ ^ 2)
  convert h using 1
  ring

lemma deriv_ergodicValue (n : ℕ) (B σ ybar y : ℝ) :
    deriv (ergodicValue n B σ ybar) y = ergodicValueDeriv n B σ ybar y :=
  (hasDerivAt_ergodicValue n B σ ybar y).deriv

lemma iteratedDeriv_two_ergodicValue (n : ℕ) (B σ ybar y : ℝ) :
    iteratedDeriv 2 (ergodicValue n B σ ybar) y = ergodicValueSecondDeriv n B σ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (ergodicValue n B σ ybar) = ergodicValueDeriv n B σ ybar :=
    funext (deriv_ergodicValue n B σ ybar)
  rw [hfun]
  exact (hasDerivAt_ergodicValueDeriv n B σ ybar y).deriv

/-- **Proposition 1(a)**: The closed-form quadratic `ergodicValue n B σ ybar` satisfies `v(0) = 0`,
the 1D radial ergodic HJB ODE `c* = B * y + 2 * σ^2 * y * v''(y) + n * σ^2 * v'(y)`,
and the full `n`-dimensional HJB PDE `c* = B * ‖p‖^2 + (σ^2 / 2) * Δ(v(‖p‖^2))`. -/
theorem ergodic_hjb_solution (n : ℕ) {B σ ybar : ℝ} (hσ : σ ≠ 0) :
    ergodicValue n B σ ybar 0 = 0 ∧
      (∀ y : ℝ, ergodicCost n B ybar =
        B * y + 2 * σ ^ 2 * y * iteratedDeriv 2 (ergodicValue n B σ ybar) y +
          (n : ℝ) * σ ^ 2 * deriv (ergodicValue n B σ ybar) y) ∧
      (∀ p : EuclideanSpace ℝ (Fin n),
        ergodicCost n B ybar =
          B * ‖p‖ ^ 2 +
            (σ ^ 2 / 2) * Δ (fun x : EuclideanSpace ℝ (Fin n) =>
              ergodicValue n B σ ybar (‖x‖ ^ 2)) p) := by
  refine ⟨by simp [ergodicValue], ?_, ?_⟩
  · intro y
    rw [deriv_ergodicValue, iteratedDeriv_two_ergodicValue]
    unfold ergodicCost ergodicValueDeriv ergodicValueSecondDeriv
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    field_simp
    ring
  · intro p
    have hv : ∀ᶠ y in 𝓝 (‖p‖ ^ 2),
        HasDerivAt (ergodicValue n B σ ybar) (ergodicValueDeriv n B σ ybar y) y :=
      Eventually.of_forall (hasDerivAt_ergodicValue n B σ ybar)
    have hv' : HasDerivAt (ergodicValueDeriv n B σ ybar)
        ((fun _ : ℝ => ergodicValueSecondDeriv n B σ) (‖p‖ ^ 2)) (‖p‖ ^ 2) :=
      hasDerivAt_ergodicValueDeriv n B σ ybar (‖p‖ ^ 2)
    rw [radial_laplacian_formula (v'' := fun _ => ergodicValueSecondDeriv n B σ) hv hv']
    unfold ergodicCost ergodicValueDeriv ergodicValueSecondDeriv
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    field_simp
    ring

/-- **Proposition 1(b)**: For `ybar = ergodicThreshold n B σ ψ`, `ergodicValue` satisfies
value matching `v(ybar) = ψ`, smooth pasting `v'(ybar) = 0`, `ybar` is the unique positive threshold
satisfying value matching (and smooth pasting), and the candidate cost at `ybar` equals `c*`. -/
theorem optimal_threshold_formula (n : ℕ) (hn : 0 < n) {B σ ψ : ℝ}
    (hB : 0 < B) (hσ : 0 < σ) (hψ : 0 < ψ) :
    let ybar := ergodicThreshold n B σ ψ
    0 < ybar ∧
      ergodicValue n B σ ybar ybar = ψ ∧
      deriv (ergodicValue n B σ ybar) ybar = 0 ∧
      (∀ y' : ℝ, 0 < y' → ergodicValue n B σ y' y' = ψ → y' = ybar) ∧
      candidateCost n B σ ψ ybar = ergodicCost n B ybar := by
  intro ybar
  have hybar_pos : 0 < ybar := ergodicThreshold_pos n hB hσ hψ
  have hybar_sq : ybar ^ 2 = 2 * ((n : ℝ) + 2) * ψ * σ ^ 2 / B :=
    ergodicThreshold_sq n hB hσ hψ
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  refine ⟨hybar_pos, ?_, ?_, ?_, ?_⟩
  · unfold ergodicValue
    have hquad : B * ybar / (((n : ℝ) + 2) * σ ^ 2) * ybar -
        B / (2 * ((n : ℝ) + 2) * σ ^ 2) * ybar ^ 2 =
        B * ybar ^ 2 / (2 * ((n : ℝ) + 2) * σ ^ 2) := by
      field_simp
      ring
    rw [hquad, hybar_sq]
    field_simp
  · rw [deriv_ergodicValue, ergodicValueDeriv]
    simp
  · intro y' hy' hvm
    have hquad : ergodicValue n B σ y' y' = B * y' ^ 2 / (2 * ((n : ℝ) + 2) * σ ^ 2) := by
      unfold ergodicValue
      field_simp
      ring
    rw [hquad] at hvm
    have hy'sq : y' ^ 2 = ybar ^ 2 := by
      rw [hybar_sq]
      field_simp at hvm ⊢
      linarith
    nlinarith [sq_nonneg (y' - ybar)]
  · unfold candidateCost ergodicCost
    have hψ_eq : ψ = B * ybar ^ 2 / (2 * ((n : ℝ) + 2) * σ ^ 2) := by
      rw [hybar_sq]
      field_simp
    rw [hψ_eq]
    have hybar_ne : ybar ≠ 0 := hybar_pos.ne'
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    field_simp
    ring

/-- **Proposition 1(c) (QVI Verification & Global Optimality)**:
1. Strict obstacle inequality `v(y) < ψ` on `[0, ybar)`.
2. Global obstacle condition `ṽ(y) ≤ ψ` for all `y ≥ 0`, with `HasDerivAt ṽ 0 ybar`.
3. Variational inequality in the adjustment region `y > ybar`: `B * y > c*`.
4. Global optimality of `ybar` among all candidate thresholds `y_cand > 0`:
   `c* ≤ c(y_cand)`, with equality iff `y_cand = ybar`. -/
theorem qvi_verification (n : ℕ) (hn : 0 < n) {B σ ψ : ℝ}
    (hB : 0 < B) (hσ : 0 < σ) (hψ : 0 < ψ) :
    let ybar := ergodicThreshold n B σ ψ
    let cstar := ergodicCost n B ybar
    (∀ y ∈ Ico (0 : ℝ) ybar, ergodicValue n B σ ybar y < ψ) ∧
      (∀ y : ℝ, 0 ≤ y → ergodicExtendedValue n B σ ψ ybar y ≤ ψ) ∧
      HasDerivAt (ergodicExtendedValue n B σ ψ ybar) 0 ybar ∧
      (∀ y : ℝ, ybar < y → cstar < B * y) ∧
      (∀ y_cand : ℝ, 0 < y_cand → cstar ≤ candidateCost n B σ ψ y_cand) ∧
      (∀ y_cand : ℝ, 0 < y_cand → (candidateCost n B σ ψ y_cand = cstar ↔ y_cand = ybar)) := by
  intro ybar cstar
  have hybar_pos : 0 < ybar := ergodicThreshold_pos n hB hσ hψ
  have hybar_sq : ybar ^ 2 = 2 * ((n : ℝ) + 2) * ψ * σ ^ 2 / B :=
    ergodicThreshold_sq n hB hσ hψ
  have hψ_eq : ψ = B * ybar ^ 2 / (2 * ((n : ℝ) + 2) * σ ^ 2) := by
    rw [hybar_sq]
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    field_simp
  have hdiff_val : ∀ y : ℝ, ergodicValue n B σ ybar y - ψ =
      -(B / (2 * ((n : ℝ) + 2) * σ ^ 2)) * (ybar - y) ^ 2 := by
    intro y
    rw [hψ_eq]
    unfold ergodicValue
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    field_simp
    ring
  have h_strict : ∀ y ∈ Ico (0 : ℝ) ybar, ergodicValue n B σ ybar y < ψ := by
    intro y hy
    rw [← sub_lt_zero, hdiff_val]
    have h1 : 0 < B / (2 * ((n : ℝ) + 2) * σ ^ 2) := by positivity
    have h2 : 0 < (ybar - y) ^ 2 := sq_pos_of_pos (sub_pos.mpr hy.2)
    linarith [mul_pos h1 h2]
  have h_le : ∀ y : ℝ, 0 ≤ y → ergodicExtendedValue n B σ ψ ybar y ≤ ψ := by
    intro y hy
    unfold ergodicExtendedValue
    split_ifs with h
    · rcases eq_or_lt_of_le h with rfl | hlt
      · rw [← sub_nonpos, hdiff_val]
        simp
      · exact (h_strict y ⟨hy, hlt⟩).le
    · exact le_rfl
  have h_pasting : HasDerivAt (ergodicExtendedValue n B σ ψ ybar) 0 ybar := by
    have h_left : HasDerivWithinAt (ergodicExtendedValue n B σ ψ ybar) 0 (Iic ybar) ybar := by
      have h_eq : Set.EqOn (ergodicExtendedValue n B σ ψ ybar) (ergodicValue n B σ ybar) (Iic ybar) :=
        fun y hy => by
          have hle : y ≤ ybar := hy
          simp only [ergodicExtendedValue, hle, ↓reduceIte]
      have hd : HasDerivWithinAt (ergodicValue n B σ ybar) 0 (Iic ybar) ybar := by
        simpa [ergodicValueDeriv] using (hasDerivAt_ergodicValue n B σ ybar ybar).hasDerivWithinAt
      exact hd.congr h_eq (by simp only [ergodicExtendedValue, le_rfl, ↓reduceIte])
    have h_right : HasDerivWithinAt (ergodicExtendedValue n B σ ψ ybar) 0 (Ici ybar) ybar := by
      have h_eq : Set.EqOn (ergodicExtendedValue n B σ ψ ybar) (fun _ => ψ) (Ici ybar) := by
        intro y hy
        unfold ergodicExtendedValue
        split_ifs with h
        · have hy_eq : y = ybar := le_antisymm h hy
          subst hy_eq
          rw [← sub_eq_zero, hdiff_val]
          simp
        · rfl
      have hval : ergodicExtendedValue n B σ ψ ybar ybar = ψ := by
        simp only [ergodicExtendedValue, le_rfl, ↓reduceIte]
        rw [← sub_eq_zero, hdiff_val]
        simp
      exact (hasDerivWithinAt_const ybar (Ici ybar) ψ).congr h_eq hval
    exact (h_left.union h_right).hasDerivAt (by rw [Set.Iic_union_Ici]; exact Filter.univ_mem)
  have h_adj : ∀ y : ℝ, ybar < y → cstar < B * y := by
    intro y hy
    have hratio : ((n : ℝ) / ((n : ℝ) + 2)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hc_lt : cstar < B * ybar := by
      dsimp only [cstar, ergodicCost]
      nlinarith [mul_pos hB hybar_pos]
    exact lt_trans hc_lt (mul_lt_mul_of_pos_left hy hB)
  have h_diff_cost : ∀ y_cand : ℝ, 0 < y_cand →
      candidateCost n B σ ψ y_cand - cstar =
        ((n : ℝ) * B / (2 * ((n : ℝ) + 2) * y_cand)) * (y_cand - ybar) ^ 2 := by
    intro y_cand hyc
    dsimp only [cstar, candidateCost, ergodicCost]
    rw [hψ_eq]
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    have hyc_ne : y_cand ≠ 0 := hyc.ne'
    field_simp
    ring
  refine ⟨h_strict, h_le, h_pasting, h_adj, ?_, ?_⟩
  · intro y_cand hyc
    rw [← sub_nonneg, h_diff_cost y_cand hyc]
    have hcoeff : 0 ≤ (n : ℝ) * B / (2 * ((n : ℝ) + 2) * y_cand) := by positivity
    exact mul_nonneg hcoeff (sq_nonneg _)
  · intro y_cand hyc
    rw [← sub_eq_zero, h_diff_cost y_cand hyc, mul_eq_zero]
    have hcoeff_pos : 0 < (n : ℝ) * B / (2 * ((n : ℝ) + 2) * y_cand) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      positivity
    simp [hcoeff_pos.ne', sub_eq_zero]

/-- **Proposition 1(d) (Comparative Statics)**:
Both the optimal threshold `ybar(n, B, σ, ψ)` and the minimal cost `c*(n, B, σ, ψ)`
are strictly increasing in `n`, `ψ`, and `σ`; `ybar` is strictly decreasing in `B`,
while `c*` is strictly increasing in `B`. -/
theorem ergodic_comparative_statics :
    (∀ n₁ n₂ : ℕ, n₁ < n₂ → ∀ {B σ ψ : ℝ}, 0 < B → 0 < σ → 0 < ψ →
      ergodicThreshold n₁ B σ ψ < ergodicThreshold n₂ B σ ψ ∧
      ergodicCost n₁ B (ergodicThreshold n₁ B σ ψ) <
        ergodicCost n₂ B (ergodicThreshold n₂ B σ ψ)) ∧
    (∀ {n : ℕ} (hn : 0 < n) {B σ ψ₁ ψ₂ : ℝ}, 0 < B → 0 < σ → 0 < ψ₁ → ψ₁ < ψ₂ →
      ergodicThreshold n B σ ψ₁ < ergodicThreshold n B σ ψ₂ ∧
      ergodicCost n B (ergodicThreshold n B σ ψ₁) <
        ergodicCost n B (ergodicThreshold n B σ ψ₂)) ∧
    (∀ {n : ℕ} (hn : 0 < n) {B σ₁ σ₂ ψ : ℝ}, 0 < B → 0 < σ₁ → σ₁ < σ₂ → 0 < ψ →
      ergodicThreshold n B σ₁ ψ < ergodicThreshold n B σ₂ ψ ∧
      ergodicCost n B (ergodicThreshold n B σ₁ ψ) <
        ergodicCost n B (ergodicThreshold n B σ₂ ψ)) ∧
    (∀ {n : ℕ} (hn : 0 < n) {B₁ B₂ σ ψ : ℝ}, 0 < B₁ → B₁ < B₂ → 0 < σ → 0 < ψ →
      ergodicThreshold n B₂ σ ψ < ergodicThreshold n B₁ σ ψ ∧
      ergodicCost n B₁ (ergodicThreshold n B₁ σ ψ) <
        ergodicCost n B₂ (ergodicThreshold n B₂ σ ψ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n₁ n₂ hn B σ ψ hB hσ hψ
    have hn_lt : (n₁ : ℝ) < (n₂ : ℝ) := Nat.cast_lt.mpr hn
    have hybar : ergodicThreshold n₁ B σ ψ < ergodicThreshold n₂ B σ ψ := by
      unfold ergodicThreshold
      exact Real.sqrt_lt_sqrt (by positivity) (by gcongr)
    have hratio : (n₁ : ℝ) / ((n₁ : ℝ) + 2) < (n₂ : ℝ) / ((n₂ : ℝ) + 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hc1_nonneg : 0 ≤ (n₁ : ℝ) / ((n₁ : ℝ) + 2) * B := by positivity
    have hybar2_pos : 0 < ergodicThreshold n₂ B σ ψ := ergodicThreshold_pos n₂ hB hσ hψ
    refine ⟨hybar, ?_⟩
    unfold ergodicCost
    calc
      (n₁ : ℝ) / ((n₁ : ℝ) + 2) * B * ergodicThreshold n₁ B σ ψ
          ≤ (n₁ : ℝ) / ((n₁ : ℝ) + 2) * B * ergodicThreshold n₂ B σ ψ := by
            exact mul_le_mul_of_nonneg_left hybar.le hc1_nonneg
      _ < (n₂ : ℝ) / ((n₂ : ℝ) + 2) * B * ergodicThreshold n₂ B σ ψ := by
            exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hratio hB) hybar2_pos
  · intro n hn B σ ψ₁ ψ₂ hB hσ hψ₁ hψ
    have hybar : ergodicThreshold n B σ ψ₁ < ergodicThreshold n B σ ψ₂ := by
      unfold ergodicThreshold
      exact Real.sqrt_lt_sqrt (by positivity) (by gcongr)
    refine ⟨hybar, ?_⟩
    unfold ergodicCost
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hcoeff : 0 < (n : ℝ) / ((n : ℝ) + 2) * B := by positivity
    exact mul_lt_mul_of_pos_left hybar hcoeff
  · intro n hn B σ₁ σ₂ ψ hB hσ₁ hσ hψ
    have hybar : ergodicThreshold n B σ₁ ψ < ergodicThreshold n B σ₂ ψ := by
      unfold ergodicThreshold
      exact Real.sqrt_lt_sqrt (by positivity) (by gcongr)
    refine ⟨hybar, ?_⟩
    unfold ergodicCost
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hcoeff : 0 < (n : ℝ) / ((n : ℝ) + 2) * B := by positivity
    exact mul_lt_mul_of_pos_left hybar hcoeff
  · intro n hn B₁ B₂ σ ψ hB₁ hB hσ hψ
    have hB₂ : 0 < B₂ := lt_trans hB₁ hB
    have hybar : ergodicThreshold n B₂ σ ψ < ergodicThreshold n B₁ σ ψ := by
      unfold ergodicThreshold
      exact Real.sqrt_lt_sqrt (by positivity) (by gcongr)
    refine ⟨hybar, ?_⟩
    have hsq1 : (B₁ * ergodicThreshold n B₁ σ ψ) ^ 2 =
        2 * ((n : ℝ) + 2) * ψ * σ ^ 2 * B₁ := by
      rw [mul_pow, ergodicThreshold_sq n hB₁ hσ hψ]
      field_simp
    have hsq2 : (B₂ * ergodicThreshold n B₂ σ ψ) ^ 2 =
        2 * ((n : ℝ) + 2) * ψ * σ ^ 2 * B₂ := by
      rw [mul_pow, ergodicThreshold_sq n hB₂ hσ hψ]
      field_simp
    have hlt_sq : (B₁ * ergodicThreshold n B₁ σ ψ) ^ 2 <
        (B₂ * ergodicThreshold n B₂ σ ψ) ^ 2 := by
      rw [hsq1, hsq2]
      gcongr
    have hBybar_lt : B₁ * ergodicThreshold n B₁ σ ψ < B₂ * ergodicThreshold n B₂ σ ψ := by
      have hpos1 : 0 ≤ B₁ * ergodicThreshold n B₁ σ ψ :=
        mul_nonneg hB₁.le (ergodicThreshold_pos n hB₁ hσ hψ).le
      have hpos2 : 0 ≤ B₂ * ergodicThreshold n B₂ σ ψ :=
        mul_nonneg hB₂.le (ergodicThreshold_pos n hB₂ hσ hψ).le
      exact (sq_lt_sq₀ hpos1 hpos2).mp hlt_sq
    unfold ergodicCost
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hratio_pos : 0 < (n : ℝ) / ((n : ℝ) + 2) := by positivity
    simpa [mul_assoc] using mul_lt_mul_of_pos_left hBybar_lt hratio_pos

end Proposition1

/-! ### Part 3: Proposition 2 — Discounted (`r > 0`) Power-Series HJB & Limit as `r → 0⁺` -/

section Proposition2

/-- Power series coefficients `a_k` for the homogeneous ODE `r φ = 2 σ^2 y φ'' + n σ^2 φ'`
with `φ(0) = 1`: `a_0 = 1`, `a_{k+1} = r / (σ^2 (k+1) (n + 2k)) * a_k`. -/
def phiCoeff (n : ℕ) (σ r : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (r / (σ ^ 2 * ((k : ℝ) + 1) * ((n : ℝ) + 2 * (k : ℝ)))) * phiCoeff n σ r k

/-- Power series coefficients `α_k` for the inhomogeneous discounted HJB ODE
`r v = B y + 2 σ^2 y v'' + n σ^2 v'` with initial value `v(0) = v₀`. -/
def discountedCoeff (n : ℕ) (B σ r v₀ : ℝ) : ℕ → ℝ
  | 0 => v₀
  | k + 1 =>
      (r * discountedCoeff n B σ r v₀ k - (if k = 1 then B else 0)) /
        (σ ^ 2 * ((k : ℝ) + 1) * ((n : ℝ) + 2 * (k : ℝ)))

/-- Homogeneous power series solution `φ_r(y) = ∑' k, a_k y^k`. -/
def phiSeries (n : ℕ) (σ r y : ℝ) : ℝ :=
  ∑' k : ℕ, phiCoeff n σ r k * y ^ k

/-- First derivative series `φ_r'(y) = ∑' k, (k + 1) a_{k+1} y^k`. -/
def phiSeriesDeriv (n : ℕ) (σ r y : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 1) * phiCoeff n σ r (k + 1) * y ^ k

/-- Second derivative series `φ_r''(y) = ∑' k, (k + 2)(k + 1) a_{k+2} y^k`. -/
def phiSeriesSecondDeriv (n : ℕ) (σ r y : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 2) * ((k : ℝ) + 1) * phiCoeff n σ r (k + 2) * y ^ k

/-- Full discounted power series value function `v_r(y) = ∑' k, α_k y^k`. -/
def discountedValue (n : ℕ) (B σ r v₀ y : ℝ) : ℝ :=
  ∑' k : ℕ, discountedCoeff n B σ r v₀ k * y ^ k

/-- First derivative series of `discountedValue`. -/
def discountedValueDeriv (n : ℕ) (B σ r v₀ y : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 1) * discountedCoeff n B σ r v₀ (k + 1) * y ^ k

/-- Second derivative series of `discountedValue`. -/
def discountedValueSecondDeriv (n : ℕ) (B σ r v₀ y : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 2) * ((k : ℝ) + 1) * discountedCoeff n B σ r v₀ (k + 2) * y ^ k

/-- Rescaled coefficient `ã_k = a_{k+1} / r` (well-behaved as `r → 0⁺`). -/
def phiTildeCoeff (n : ℕ) (σ r : ℝ) : ℕ → ℝ
  | 0 => 1 / ((n : ℝ) * σ ^ 2)
  | k + 1 => (r / (σ ^ 2 * ((k : ℝ) + 2) * ((n : ℝ) + 2 * ((k : ℝ) + 1)))) * phiTildeCoeff n σ r k

/-- Rescaled derivative `φ̃_r'(y) = (φ_r'(y)) / r = ∑' k, (k + 1) ã_k y^k`. -/
def phiTildeDeriv (n : ℕ) (σ r y : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 1) * phiTildeCoeff n σ r k * y ^ k

/-- Second-order rescaled numerator `ψ_r(y) = (y φ̃_r'(y) - φ̃_r(y)) / r`. -/
def phiPsiCoeff (n : ℕ) (σ r : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) / (σ ^ 2 * ((k : ℝ) + 2) * ((n : ℝ) + 2 * ((k : ℝ) + 1))) * phiTildeCoeff n σ r k

def phiPsi (n : ℕ) (σ r y : ℝ) : ℝ :=
  ∑' k : ℕ, phiPsiCoeff n σ r k * y ^ (k + 2)

/-- Smooth-pasting gap function `F(r, y) = (B / r) * (y - (φ_r(y) - 1) / φ_r'(y))`. -/
def freeBoundaryGap (n : ℕ) (B σ r y : ℝ) : ℝ :=
  (B / r) * (y - (phiSeries n σ r y - 1) / phiSeriesDeriv n σ r y)

lemma phiCoeff_pos (n : ℕ) (hn : 0 < n) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    ∀ k : ℕ, 0 < phiCoeff n σ r k
  | 0 => by simp [phiCoeff]
  | k + 1 => by
      rw [phiCoeff]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      exact mul_pos (by positivity) (phiCoeff_pos n hn hσ hr k)

lemma phiCoeff_nonneg (n : ℕ) (hn : 0 < n) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r) :
    ∀ k : ℕ, 0 ≤ phiCoeff n σ r k
  | 0 => by simp [phiCoeff]
  | k + 1 => by
      rw [phiCoeff]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      exact mul_nonneg (by positivity) (phiCoeff_nonneg n hn hσ hr k)

lemma phiCoeff_le_pow_div_factorial (n : ℕ) (hn : 0 < n) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r) :
    ∀ k : ℕ, phiCoeff n σ r k ≤ (r / σ ^ 2) ^ k / (k.factorial : ℝ)
  | 0 => by simp [phiCoeff]
  | k + 1 => by
      have ih := phiCoeff_le_pow_div_factorial n hn hσ hr k
      rw [phiCoeff]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 2 * (k : ℝ) := by
        have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hden_ge : σ ^ 2 * ((k : ℝ) + 1) ≤
          σ ^ 2 * ((k : ℝ) + 1) * ((n : ℝ) + 2 * (k : ℝ)) := by
        have hpos : 0 ≤ σ ^ 2 * ((k : ℝ) + 1) := by positivity
        simpa using mul_le_mul_of_nonneg_left hn1 hpos
      have hstep : r / (σ ^ 2 * ((k : ℝ) + 1) * ((n : ℝ) + 2 * (k : ℝ))) ≤
          r / (σ ^ 2 * ((k : ℝ) + 1)) :=
        div_le_div_of_nonneg_left hr (by positivity) hden_ge
      calc
        r / (σ ^ 2 * ((k : ℝ) + 1) * ((n : ℝ) + 2 * (k : ℝ))) * phiCoeff n σ r k
            ≤ (r / (σ ^ 2 * ((k : ℝ) + 1))) * ((r / σ ^ 2) ^ k / (k.factorial : ℝ)) :=
              mul_le_mul hstep ih (phiCoeff_nonneg n hn hσ hr k) (by positivity)
        _ = (r / σ ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
              rw [show r / (σ ^ 2 * ((k : ℝ) + 1)) = (r / σ ^ 2) / ((k + 1 : ℕ) : ℝ) by
                    push_cast; rw [div_div],
                div_mul_div_comm, ← pow_succ' (r / σ ^ 2) k, ← Nat.cast_mul,
                show (k + 1) * k.factorial = (k + 1).factorial from (Nat.factorial_succ k).symm]

lemma phiCoeff_abs_le (n : ℕ) (hn : 0 < n) {σ r : ℝ} (hσ : 0 < σ) :
    ∀ k : ℕ, |phiCoeff n σ r k| ≤ (|r| / σ ^ 2) ^ k / (k.factorial : ℝ)
  | 0 => by simp [phiCoeff]
  | k + 1 => by
      have ih := phiCoeff_abs_le n hn (r := r) hσ k
      rw [phiCoeff, abs_mul, abs_div]
      have hden_pos : 0 < σ ^ 2 * ((k : ℝ) + 1) * ((n : ℝ) + 2 * (k : ℝ)) := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        positivity
      rw [abs_of_pos hden_pos]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 2 * (k : ℝ) := by
        have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hden_ge : σ ^ 2 * ((k : ℝ) + 1) ≤
          σ ^ 2 * ((k : ℝ) + 1) * ((n : ℝ) + 2 * (k : ℝ)) := by
        have hpos : 0 ≤ σ ^ 2 * ((k : ℝ) + 1) := by positivity
        simpa using mul_le_mul_of_nonneg_left hn1 hpos
      have hstep : |r| / (σ ^ 2 * ((k : ℝ) + 1) * ((n : ℝ) + 2 * (k : ℝ))) ≤
          |r| / (σ ^ 2 * ((k : ℝ) + 1)) :=
        div_le_div_of_nonneg_left (abs_nonneg r) (by positivity) hden_ge
      calc
        |r| / (σ ^ 2 * ((k : ℝ) + 1) * ((n : ℝ) + 2 * (k : ℝ))) * |phiCoeff n σ r k|
            ≤ (|r| / (σ ^ 2 * ((k : ℝ) + 1))) * ((|r| / σ ^ 2) ^ k / (k.factorial : ℝ)) :=
              mul_le_mul hstep ih (abs_nonneg _) (by positivity)
        _ = (|r| / σ ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
              rw [show |r| / (σ ^ 2 * ((k : ℝ) + 1)) = (|r| / σ ^ 2) / ((k + 1 : ℕ) : ℝ) by
                    push_cast; rw [div_div],
                div_mul_div_comm, ← pow_succ' (|r| / σ ^ 2) k, ← Nat.cast_mul,
                show (k + 1) * k.factorial = (k + 1).factorial from (Nat.factorial_succ k).symm]

lemma summable_phiCoeff (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) (r y : ℝ) :
    Summable (fun k : ℕ => phiCoeff n σ r k * y ^ k) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ((|r| / σ ^ 2) * |y|)) ?_
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    |phiCoeff n σ r k| * |y| ^ k
        ≤ ((|r| / σ ^ 2) ^ k / (k.factorial : ℝ)) * |y| ^ k :=
          mul_le_mul_of_nonneg_right (phiCoeff_abs_le n hn hσ k) (pow_nonneg (abs_nonneg y) k)
    _ = (|r| / σ ^ 2 * |y|) ^ k / (k.factorial : ℝ) := by
          rw [mul_pow]
          ring

lemma summable_phiCoeff_deriv (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) (r y : ℝ) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * phiCoeff n σ r (k + 1) * y ^ k) := by
  have hbound : Summable (fun k : ℕ => (|r| / σ ^ 2) * ((|r| / σ ^ 2 * |y|) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ((|r| / σ ^ 2) * |y|)).mul_left (|r| / σ ^ 2)
  refine Summable.of_norm_bounded hbound ?_
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
    abs_pow]
  have h1 : ((k : ℝ) + 1) * |phiCoeff n σ r (k + 1)| ≤
      (|r| / σ ^ 2) * ((|r| / σ ^ 2) ^ k / (k.factorial : ℝ)) := by
    have hle := phiCoeff_abs_le n hn (r := r) hσ (k + 1)
    calc
      ((k : ℝ) + 1) * |phiCoeff n σ r (k + 1)|
          ≤ ((k : ℝ) + 1) * ((|r| / σ ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (|r| / σ ^ 2) * ((|r| / σ ^ 2) ^ k / (k.factorial : ℝ)) := by
            rw [Nat.factorial_succ, pow_succ']
            push_cast
            have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
            have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            field_simp
  calc
    ((k : ℝ) + 1) * |phiCoeff n σ r (k + 1)| * |y| ^ k
        ≤ ((|r| / σ ^ 2) * ((|r| / σ ^ 2) ^ k / (k.factorial : ℝ))) * |y| ^ k :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg y) k)
    _ = (|r| / σ ^ 2) * ((|r| / σ ^ 2 * |y|) ^ k / (k.factorial : ℝ)) := by
          rw [mul_pow]
          ring

lemma summable_phiCoeff_secondDeriv (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) (r y : ℝ) :
    Summable (fun k : ℕ => ((k : ℝ) + 2) * ((k : ℝ) + 1) * phiCoeff n σ r (k + 2) * y ^ k) := by
  have hbound : Summable (fun k : ℕ =>
      (|r| / σ ^ 2) ^ 2 * ((|r| / σ ^ 2 * |y|) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ((|r| / σ ^ 2) * |y|)).mul_left ((|r| / σ ^ 2) ^ 2)
  refine Summable.of_norm_bounded hbound ?_
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2),
    abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), abs_pow]
  have h1 : ((k : ℝ) + 2) * ((k : ℝ) + 1) * |phiCoeff n σ r (k + 2)| ≤
      (|r| / σ ^ 2) ^ 2 * ((|r| / σ ^ 2) ^ k / (k.factorial : ℝ)) := by
    have hle := phiCoeff_abs_le n hn (r := r) hσ (k + 2)
    calc
      ((k : ℝ) + 2) * ((k : ℝ) + 1) * |phiCoeff n σ r (k + 2)|
          ≤ ((k : ℝ) + 2) * ((k : ℝ) + 1) * ((|r| / σ ^ 2) ^ (k + 2) / ((k + 2).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (|r| / σ ^ 2) ^ 2 * ((|r| / σ ^ 2) ^ k / (k.factorial : ℝ)) := by
            rw [Nat.factorial_succ, Nat.factorial_succ, pow_add]
            push_cast
            have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
            have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
            have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            field_simp
            ring
  calc
    ((k : ℝ) + 2) * ((k : ℝ) + 1) * |phiCoeff n σ r (k + 2)| * |y| ^ k
        ≤ ((|r| / σ ^ 2) ^ 2 * ((|r| / σ ^ 2) ^ k / (k.factorial : ℝ))) * |y| ^ k :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg y) k)
    _ = (|r| / σ ^ 2) ^ 2 * ((|r| / σ ^ 2 * |y|) ^ k / (k.factorial : ℝ)) := by
          rw [mul_pow]
          ring

lemma summable_phiCoeff_thirdDeriv (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) (r y : ℝ) :
    Summable (fun k : ℕ =>
      ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * phiCoeff n σ r (k + 3) * y ^ k) := by
  have hbound : Summable (fun k : ℕ =>
      (|r| / σ ^ 2) ^ 3 * ((|r| / σ ^ 2 * |y|) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ((|r| / σ ^ 2) * |y|)).mul_left ((|r| / σ ^ 2) ^ 3)
  refine Summable.of_norm_bounded hbound ?_
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 3),
    abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2),
    abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), abs_pow]
  have h1 : ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * |phiCoeff n σ r (k + 3)| ≤
      (|r| / σ ^ 2) ^ 3 * ((|r| / σ ^ 2) ^ k / (k.factorial : ℝ)) := by
    have hle := phiCoeff_abs_le n hn (r := r) hσ (k + 3)
    calc
      ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * |phiCoeff n σ r (k + 3)|
          ≤ ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) *
              ((|r| / σ ^ 2) ^ (k + 3) / ((k + 3).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (|r| / σ ^ 2) ^ 3 * ((|r| / σ ^ 2) ^ k / (k.factorial : ℝ)) := by
            rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_add]
            push_cast
            have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
            have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
            have hk3 : (k : ℝ) + 1 + 1 + 1 ≠ 0 := by positivity
            have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            field_simp
            ring
  calc
    ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * |phiCoeff n σ r (k + 3)| * |y| ^ k
        ≤ ((|r| / σ ^ 2) ^ 3 * ((|r| / σ ^ 2) ^ k / (k.factorial : ℝ))) * |y| ^ k :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg y) k)
    _ = (|r| / σ ^ 2) ^ 3 * ((|r| / σ ^ 2 * |y|) ^ k / (k.factorial : ℝ)) := by
          rw [mul_pow]
          ring

lemma hasDerivAt_phiSeries (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) (r y : ℝ) :
    HasDerivAt (phiSeries n σ r) (phiSeriesDeriv n σ r y) y := by
  let R : ℝ := |y| + 1
  have hR : 0 < R := by positivity
  have hy_mem : y ∈ Set.Ioo (-R) R := by
    rw [Set.mem_Ioo]
    constructor <;> linarith [neg_abs_le y, le_abs_self y]
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hR⟩
  have hderiv_term : ∀ k : ℕ, ∀ z : ℝ, z ∈ Set.Ioo (-R) R →
      HasDerivAt (fun t : ℝ => phiCoeff n σ r k * t ^ k)
        (if k = 0 then 0 else (k : ℝ) * phiCoeff n σ r k * z ^ (k - 1)) z := by
    intro k z _
    cases k with
    | zero =>
      simpa using hasDerivAt_const z (phiCoeff n σ r 0)
    | succ k =>
      have h := (hasDerivAt_pow (k + 1) z).const_mul (phiCoeff n σ r (k + 1))
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact h.congr_deriv (by push_cast; ring)
  let u : ℕ → ℝ := fun k =>
    if k = 0 then 0 else (k : ℝ) * |phiCoeff n σ r k| * R ^ (k - 1)
  have hu : Summable u := by
    have hshift : Summable (fun k : ℕ => u (k + 1)) := by
      have hsum : Summable (fun k : ℕ => ((k : ℝ) + 1) * phiCoeff n σ |r| (k + 1) * R ^ k) :=
        summable_phiCoeff_deriv n hn hσ |r| R
      refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hsum
      · simp only [u, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
        positivity
      · simp only [u, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
        have hle : |phiCoeff n σ r (k + 1)| ≤ phiCoeff n σ |r| (k + 1) := by
          have : ∀ m : ℕ, |phiCoeff n σ r m| = phiCoeff n σ |r| m := by
            intro m
            induction m with
            | zero => simp [phiCoeff]
            | succ m ih =>
              rw [phiCoeff, phiCoeff, abs_mul, abs_div,
                abs_of_pos (by have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity :
                  0 < σ ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 2 * (m : ℝ))), ih]
          exact (this (k + 1)).le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
          (pow_nonneg hR.le k)
    exact (summable_nat_add_iff 1).mp hshift
  have hbound : ∀ k : ℕ, ∀ z : ℝ, z ∈ Set.Ioo (-R) R →
      ‖if k = 0 then 0 else (k : ℝ) * phiCoeff n σ r k * z ^ (k - 1)‖ ≤ u k := by
    intro k z hz
    cases k with
    | zero => simp [u]
    | succ k =>
      simp only [u, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), abs_pow]
      have hzR : |z| ≤ R := abs_le.mpr ⟨hz.1.le, hz.2.le⟩
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hzR k) (by positivity)
  have hsum0 : Summable (fun k : ℕ => phiCoeff n σ r k * (0 : ℝ) ^ k) :=
    summable_phiCoeff n hn hσ r 0
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    hderiv_term hbound h0_mem hsum0 hy_mem
  have hval : (∑' k : ℕ, if k = 0 then (0 : ℝ) else
      (k : ℝ) * phiCoeff n σ r k * y ^ (k - 1)) = phiSeriesDeriv n σ r y := by
    have hsum_shift : Summable (fun k : ℕ =>
        if k = 0 then (0 : ℝ) else (k : ℝ) * phiCoeff n σ r k * y ^ (k - 1)) := by
      refine (summable_nat_add_iff 1).mp ?_
      simpa using summable_phiCoeff_deriv n hn hσ r y
    rw [← hsum_shift.sum_add_tsum_nat_add 1]
    simp [phiSeriesDeriv]
  rw [hval] at hd
  exact hd

lemma hasDerivAt_phiSeriesDeriv (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) (r y : ℝ) :
    HasDerivAt (phiSeriesDeriv n σ r) (phiSeriesSecondDeriv n σ r y) y := by
  let R : ℝ := |y| + 1
  have hR : 0 < R := by positivity
  have hy_mem : y ∈ Set.Ioo (-R) R := by
    rw [Set.mem_Ioo]
    constructor <;> linarith [neg_abs_le y, le_abs_self y]
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hR⟩
  have hderiv_term : ∀ k : ℕ, ∀ z : ℝ, z ∈ Set.Ioo (-R) R →
      HasDerivAt (fun t : ℝ => ((k : ℝ) + 1) * phiCoeff n σ r (k + 1) * t ^ k)
        (if k = 0 then 0 else
          (k : ℝ) * (((k : ℝ) + 1) * phiCoeff n σ r (k + 1)) * z ^ (k - 1)) z := by
    intro k z _
    cases k with
    | zero =>
      simpa using hasDerivAt_const z ((0 + 1 : ℝ) * phiCoeff n σ r 1)
    | succ k =>
      have h := (hasDerivAt_pow (k + 1) z).const_mul (((k + 1 : ℝ) + 1) * phiCoeff n σ r (k + 2))
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h ⊢
      have h' : HasDerivAt
          (fun t : ℝ => (((k + 1 : ℕ) : ℝ) + 1) * phiCoeff n σ r (k + 1 + 1) * t ^ (k + 1))
          (((k + 1 : ℝ) + 1) * phiCoeff n σ r (k + 2) * (↑(k + 1) * z ^ k)) z :=
        h.congr_of_eventuallyEq
          (Eventually.of_forall fun t => by push_cast; rw [show k + 1 + 1 = k + 2 from rfl])
      exact h'.congr_deriv (by rw [show k + 1 + 1 = k + 2 from rfl]; push_cast; ring)
  have habs_phi : ∀ m : ℕ, |phiCoeff n σ r m| = phiCoeff n σ |r| m := by
    intro m
    induction m with
    | zero => simp [phiCoeff]
    | succ m ih =>
      rw [phiCoeff, phiCoeff, abs_mul, abs_div,
        abs_of_pos (by have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity :
          0 < σ ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 2 * (m : ℝ))), ih]
  let u : ℕ → ℝ := fun k =>
    if k = 0 then 0 else
      (k : ℝ) * (((k : ℝ) + 1) * |phiCoeff n σ r (k + 1)|) * R ^ (k - 1)
  have hu : Summable u := by
    have hshift : Summable (fun k : ℕ => u (k + 1)) := by
      have hsum : Summable (fun k : ℕ =>
          ((k : ℝ) + 2) * ((k : ℝ) + 1) * phiCoeff n σ |r| (k + 2) * R ^ k) :=
        summable_phiCoeff_secondDeriv n hn hσ |r| R
      refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hsum
      · simp only [u, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
        positivity
      · simp only [u, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
          habs_phi]
        refine le_of_eq ?_
        ring
    exact (summable_nat_add_iff 1).mp hshift
  have hbound : ∀ k : ℕ, ∀ z : ℝ, z ∈ Set.Ioo (-R) R →
      ‖if k = 0 then 0 else
          (k : ℝ) * (((k : ℝ) + 1) * phiCoeff n σ r (k + 1)) * z ^ (k - 1)‖ ≤ u k := by
    intro k z hz
    cases k with
    | zero => simp [u]
    | succ k =>
      simp only [u, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
        abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1 + 1), abs_pow]
      have hzR : |z| ≤ R := abs_le.mpr ⟨hz.1.le, hz.2.le⟩
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hzR k) (by positivity)
  have hsum0 : Summable (fun k : ℕ =>
      ((k : ℝ) + 1) * phiCoeff n σ r (k + 1) * (0 : ℝ) ^ k) :=
    summable_phiCoeff_deriv n hn hσ r 0
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    hderiv_term hbound h0_mem hsum0 hy_mem
  have hval : (∑' k : ℕ, if k = 0 then (0 : ℝ) else
      (k : ℝ) * (((k : ℝ) + 1) * phiCoeff n σ r (k + 1)) * y ^ (k - 1)) =
      phiSeriesSecondDeriv n σ r y := by
    have hsum_shift : Summable (fun k : ℕ =>
        if k = 0 then (0 : ℝ) else
          (k : ℝ) * (((k : ℝ) + 1) * phiCoeff n σ r (k + 1)) * y ^ (k - 1)) := by
      refine (summable_nat_add_iff 1).mp ?_
      have hss := summable_phiCoeff_secondDeriv n hn hσ r y
      refine hss.congr fun k => ?_
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      ring
    rw [← hsum_shift.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, ↓reduceIte, zero_add]
    congr 1
    ext k
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring
  rw [hval] at hd
  exact hd

lemma phiSeries_ode (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) (r y : ℝ) :
    r * phiSeries n σ r y =
      2 * σ ^ 2 * y * phiSeriesSecondDeriv n σ r y +
        (n : ℝ) * σ ^ 2 * phiSeriesDeriv n σ r y := by
  have h1 : Summable (fun k : ℕ => ((k : ℝ) + 1) * phiCoeff n σ r (k + 1) * y ^ k) :=
    summable_phiCoeff_deriv n hn hσ r y
  have h2 : Summable (fun k : ℕ => ((k : ℝ) + 2) * ((k : ℝ) + 1) * phiCoeff n σ r (k + 2) * y ^ k) :=
    summable_phiCoeff_secondDeriv n hn hσ r y
  have hy2 : 2 * σ ^ 2 * y * phiSeriesSecondDeriv n σ r y =
      ∑' k : ℕ, 2 * σ ^ 2 * (k : ℝ) * ((k : ℝ) + 1) * phiCoeff n σ r (k + 1) * y ^ k := by
    unfold phiSeriesSecondDeriv
    rw [← tsum_mul_left]
    have hshift : Summable (fun k : ℕ =>
        2 * σ ^ 2 * (k : ℝ) * ((k : ℝ) + 1) * phiCoeff n σ r (k + 1) * y ^ k) := by
      refine (summable_nat_add_iff 1).mp ?_
      refine (h2.mul_left (2 * σ ^ 2 * y)).congr fun k => ?_
      rw [pow_succ']
      push_cast
      ring
    rw [← hshift.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_mul, zero_add]
    congr 1
    ext k
    rw [pow_succ']
    push_cast
    ring
  rw [hy2]
  unfold phiSeries phiSeriesDeriv
  rw [← tsum_mul_left, ← tsum_mul_left]
  have h_sum1 : Summable (fun k : ℕ =>
      2 * σ ^ 2 * (k : ℝ) * ((k : ℝ) + 1) * phiCoeff n σ r (k + 1) * y ^ k) := by
    refine (summable_nat_add_iff 1).mp ?_
    refine (h2.mul_left (2 * σ ^ 2 * y)).congr fun k => ?_
    rw [pow_succ']
    push_cast
    ring
  have h_sum2 : Summable (fun k : ℕ =>
      (n : ℝ) * σ ^ 2 * (((k : ℝ) + 1) * phiCoeff n σ r (k + 1) * y ^ k)) :=
    h1.mul_left ((n : ℝ) * σ ^ 2)
  rw [← h_sum1.tsum_add h_sum2]
  refine tsum_congr fun k => ?_
  rw [phiCoeff]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : σ ^ 2 * ((k : ℝ) + 1) * ((n : ℝ) + 2 * (k : ℝ)) ≠ 0 := by positivity
  field_simp
  ring

lemma phiSeries_zero (n : ℕ) (σ r : ℝ) : phiSeries n σ r 0 = 1 := by
  unfold phiSeries
  have h : (fun k : ℕ => phiCoeff n σ r k * (0 : ℝ) ^ k) =
      fun k => if k = 0 then 1 else 0 := by
    ext k
    cases k with
    | zero => simp [phiCoeff]
    | succ k => simp
  rw [h, tsum_ite_eq]

lemma phiSeriesDeriv_zero (n : ℕ) (σ r : ℝ) :
    phiSeriesDeriv n σ r 0 = r / ((n : ℝ) * σ ^ 2) := by
  unfold phiSeriesDeriv
  have h : (fun k : ℕ => ((k : ℝ) + 1) * phiCoeff n σ r (k + 1) * (0 : ℝ) ^ k) =
      fun k => if k = 0 then r / ((n : ℝ) * σ ^ 2) else 0 := by
    ext k
    cases k with
    | zero => simp [phiCoeff, mul_comm]
    | succ k => simp
  rw [h, tsum_ite_eq]

lemma phiSeries_gt_one (n : ℕ) (hn : 0 < n) {σ r y : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (hy : 0 < y) :
    1 < phiSeries n σ r y := by
  have hsum : Summable (fun k : ℕ => phiCoeff n σ r k * y ^ k) :=
    summable_phiCoeff n hn hσ r y
  unfold phiSeries
  rw [← hsum.sum_add_tsum_nat_add 2]
  have hnonneg : 0 ≤ ∑' k : ℕ, phiCoeff n σ r (k + 2) * y ^ (k + 2) :=
    tsum_nonneg fun k => mul_nonneg (phiCoeff_nonneg n hn hσ hr.le (k + 2)) (pow_nonneg hy.le _)
  have hterm1 : 0 < phiCoeff n σ r 1 * y :=
    mul_pos (phiCoeff_pos n hn hσ hr 1) hy
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
    pow_one] at hterm1 ⊢
  rw [show phiCoeff n σ r 0 = 1 by rfl]
  linarith

lemma phiSeriesDeriv_pos (n : ℕ) (hn : 0 < n) {σ r y : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (hy : 0 ≤ y) :
    0 < phiSeriesDeriv n σ r y := by
  have hsum : Summable (fun k : ℕ => ((k : ℝ) + 1) * phiCoeff n σ r (k + 1) * y ^ k) :=
    summable_phiCoeff_deriv n hn hσ r y
  unfold phiSeriesDeriv
  rw [← hsum.sum_add_tsum_nat_add 1]
  have hnonneg : 0 ≤ ∑' k : ℕ,
      (((k + 1 : ℕ) : ℝ) + 1) * phiCoeff n σ r (k + 2) * y ^ (k + 1) :=
    tsum_nonneg fun k =>
      mul_nonneg (mul_nonneg (by positivity) (phiCoeff_nonneg n hn hσ hr.le (k + 2)))
        (pow_nonneg hy _)
  have h0 : 0 < ((0 : ℕ) + 1 : ℝ) * phiCoeff n σ r 1 * y ^ 0 := by
    simpa using phiCoeff_pos n hn hσ hr 1
  simp only [Finset.sum_range_one] at h0 ⊢
  linarith

lemma phiSeriesSecondDeriv_pos (n : ℕ) (hn : 0 < n) {σ r y : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (hy : 0 ≤ y) :
    0 < phiSeriesSecondDeriv n σ r y := by
  have hsum : Summable (fun k : ℕ =>
      ((k : ℝ) + 2) * ((k : ℝ) + 1) * phiCoeff n σ r (k + 2) * y ^ k) :=
    summable_phiCoeff_secondDeriv n hn hσ r y
  unfold phiSeriesSecondDeriv
  rw [← hsum.sum_add_tsum_nat_add 1]
  have hnonneg : 0 ≤ ∑' k : ℕ,
      (((k + 1 : ℕ) : ℝ) + 2) * (((k + 1 : ℕ) : ℝ) + 1) * phiCoeff n σ r (k + 3) * y ^ (k + 1) :=
    tsum_nonneg fun k =>
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (phiCoeff_nonneg n hn hσ hr.le (k + 3))) (pow_nonneg hy _)
  have h0 : 0 < ((0 : ℕ) + 2 : ℝ) * ((0 : ℕ) + 1 : ℝ) * phiCoeff n σ r 2 * y ^ 0 := by
    have hpos_coeff : (0 : ℝ) < ((0 : ℕ) + 2 : ℝ) * ((0 : ℕ) + 1 : ℝ) := by norm_num
    simpa using mul_pos hpos_coeff (phiCoeff_pos n hn hσ hr 2)
  simp only [Finset.sum_range_one] at h0 ⊢
  linarith

lemma discountedCoeff_decomposition (n : ℕ) (hn : 0 < n) {B σ r : ℝ}
    (hσ : 0 < σ) (hr : r ≠ 0) (v₀ : ℝ) :
    ∀ k : ℕ, discountedCoeff n B σ r v₀ k =
      (v₀ - (n : ℝ) * B * σ ^ 2 / r ^ 2) * phiCoeff n σ r k +
        (if k = 0 then (n : ℝ) * B * σ ^ 2 / r ^ 2 else if k = 1 then B / r else 0)
  | 0 => by simp [discountedCoeff, phiCoeff]
  | 1 => by
      simp only [discountedCoeff, phiCoeff, Nat.cast_zero, zero_add, mul_one, mul_zero, add_zero,
        ↓reduceIte, one_ne_zero, zero_ne_one]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
      field_simp
      ring
  | 2 => by
      have ih := discountedCoeff_decomposition n hn (B := B) hσ hr v₀ 1
      simp only [discountedCoeff] at ih ⊢
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      rw [ih]
      simp only [phiCoeff, Nat.cast_zero, zero_add, mul_one, mul_zero, add_zero, one_ne_zero,
        ↓reduceIte, Nat.cast_one, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      field_simp
      ring
  | k + 3 => by
      have ih := discountedCoeff_decomposition n hn (B := B) hσ hr v₀ (k + 2)
      rw [discountedCoeff]
      conv_rhs => rw [phiCoeff]
      have hk2_ne1 : k + 2 ≠ 1 := by omega
      have hk3_ne0 : k + 3 ≠ 0 := by omega
      have hk3_ne1 : k + 3 ≠ 1 := by omega
      have hk2_ne0 : k + 2 ≠ 0 := by omega
      simp only [hk2_ne1, ↓reduceIte, sub_zero, hk3_ne0, hk3_ne1, hk2_ne0, add_zero] at ih ⊢
      rw [ih]
      push_cast
      ring

lemma discountedValue_eq_affine_phi (n : ℕ) (hn : 0 < n) {B σ r : ℝ}
    (hσ : 0 < σ) (hr : r ≠ 0) (v₀ y : ℝ) :
    discountedValue n B σ r v₀ y =
      (v₀ - (n : ℝ) * B * σ ^ 2 / r ^ 2) * phiSeries n σ r y +
        (B / r) * y + (n : ℝ) * B * σ ^ 2 / r ^ 2 := by
  unfold discountedValue phiSeries
  have hde : (fun k : ℕ => discountedCoeff n B σ r v₀ k * y ^ k) =
      fun k : ℕ => ((v₀ - (n : ℝ) * B * σ ^ 2 / r ^ 2) * (phiCoeff n σ r k * y ^ k)) +
        (if k = 0 then (n : ℝ) * B * σ ^ 2 / r ^ 2 else if k = 1 then (B / r) * y else 0) := by
    ext k
    rw [discountedCoeff_decomposition n hn hσ hr v₀ k]
    rcases k with (_ | _ | k)
    · simp
    · simp; ring
    · simp only [Nat.add_eq_zero_iff, and_false, ↓reduceIte,
        Nat.reduceEqDiff, add_zero]
      ring
  have h1 : Summable (fun k : ℕ => (v₀ - (n : ℝ) * B * σ ^ 2 / r ^ 2) * (phiCoeff n σ r k * y ^ k)) :=
    (summable_phiCoeff n hn hσ r y).mul_left _
  have h2 : Summable (fun k : ℕ =>
      if k = 0 then (n : ℝ) * B * σ ^ 2 / r ^ 2 else if k = 1 then (B / r) * y else 0) := by
    refine summable_of_ne_finset_zero (s := {0, 1}) ?_
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hk.1, hk.2]
  rw [hde, h1.tsum_add h2, tsum_mul_left]
  have h2sum : (∑' k : ℕ,
      if k = 0 then (n : ℝ) * B * σ ^ 2 / r ^ 2 else if k = 1 then (B / r) * y else 0) =
      (B / r) * y + (n : ℝ) * B * σ ^ 2 / r ^ 2 := by
    rw [tsum_eq_sum (s := {0, 1}) (by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2])]
    rw [Finset.sum_pair (by decide)]
    simp [add_comm]
  rw [h2sum]
  ring

lemma hasDerivAt_discountedValue (n : ℕ) (hn : 0 < n) {B σ r : ℝ}
    (hσ : 0 < σ) (hr : r ≠ 0) (v₀ y : ℝ) :
    HasDerivAt (discountedValue n B σ r v₀)
      ((v₀ - (n : ℝ) * B * σ ^ 2 / r ^ 2) * phiSeriesDeriv n σ r y + B / r) y := by
  have hfun : discountedValue n B σ r v₀ = fun t : ℝ =>
      (v₀ - (n : ℝ) * B * σ ^ 2 / r ^ 2) * phiSeries n σ r t +
        (B / r) * t + (n : ℝ) * B * σ ^ 2 / r ^ 2 :=
    funext (discountedValue_eq_affine_phi n hn hσ hr v₀)
  rw [hfun]
  have hd1 := (hasDerivAt_phiSeries n hn hσ r y).const_mul (v₀ - (n : ℝ) * B * σ ^ 2 / r ^ 2)
  have hd2 := (hasDerivAt_id y).const_mul (B / r)
  simpa using (hd1.add hd2).add_const ((n : ℝ) * B * σ ^ 2 / r ^ 2)

lemma hasDerivAt_discountedValue_deriv (n : ℕ) (hn : 0 < n) {B σ r : ℝ}
    (hσ : 0 < σ) (hr : r ≠ 0) (v₀ y : ℝ) :
    HasDerivAt (deriv (discountedValue n B σ r v₀))
      ((v₀ - (n : ℝ) * B * σ ^ 2 / r ^ 2) * phiSeriesSecondDeriv n σ r y) y := by
  have hfun : deriv (discountedValue n B σ r v₀) = fun t : ℝ =>
      (v₀ - (n : ℝ) * B * σ ^ 2 / r ^ 2) * phiSeriesDeriv n σ r t + B / r := by
    ext t
    exact (hasDerivAt_discountedValue n hn hσ hr v₀ t).deriv
  rw [hfun]
  have hd := (hasDerivAt_phiSeriesDeriv n hn hσ r y).const_mul (v₀ - (n : ℝ) * B * σ ^ 2 / r ^ 2)
  simpa using hd.add_const (B / r)

/-- **Proposition 2(a)**: For any `r ≠ 0`, `σ > 0`, `n ≥ 1`, and initial value `v₀`,
the power series `discountedValue n B σ r v₀` converges globally on `ℝ`, is twice differentiable,
satisfies `v_r(0) = v₀`, and solves the discounted radial HJB ODE
`r * v_r(y) = B * y + 2 * σ^2 * y * v_r''(y) + n * σ^2 * v_r'(y)` for all `y : ℝ`. -/
theorem discounted_hjb_power_series (n : ℕ) (hn : 0 < n) {B σ r : ℝ}
    (hσ : 0 < σ) (hr : r ≠ 0) (v₀ : ℝ) :
    (∀ y : ℝ, Summable (fun k : ℕ => discountedCoeff n B σ r v₀ k * y ^ k)) ∧
      discountedValue n B σ r v₀ 0 = v₀ ∧
      (∀ y : ℝ,
        r * discountedValue n B σ r v₀ y =
          B * y +
            2 * σ ^ 2 * y * iteratedDeriv 2 (discountedValue n B σ r v₀) y +
            (n : ℝ) * σ ^ 2 * deriv (discountedValue n B σ r v₀) y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    have hde : (fun k : ℕ => discountedCoeff n B σ r v₀ k * y ^ k) =
        fun k : ℕ => ((v₀ - (n : ℝ) * B * σ ^ 2 / r ^ 2) * (phiCoeff n σ r k * y ^ k)) +
          (if k = 0 then (n : ℝ) * B * σ ^ 2 / r ^ 2 else if k = 1 then (B / r) * y else 0) := by
      ext k
      rw [discountedCoeff_decomposition n hn hσ hr v₀ k]
      rcases k with (_ | _ | k)
      · simp
      · simp; ring
      · simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
          Nat.reduceEqDiff, add_zero]
        ring
    rw [hde]
    refine ((summable_phiCoeff n hn hσ r y).mul_left _).add ?_
    refine summable_of_ne_finset_zero (s := {0, 1}) ?_
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hk.1, hk.2]
  · rw [discountedValue_eq_affine_phi n hn hσ hr v₀ 0, phiSeries_zero]
    ring
  · intro y
    have hd1 : deriv (discountedValue n B σ r v₀) y =
        (v₀ - (n : ℝ) * B * σ ^ 2 / r ^ 2) * phiSeriesDeriv n σ r y + B / r :=
      (hasDerivAt_discountedValue n hn hσ hr v₀ y).deriv
    have hd2 : iteratedDeriv 2 (discountedValue n B σ r v₀) y =
        (v₀ - (n : ℝ) * B * σ ^ 2 / r ^ 2) * phiSeriesSecondDeriv n σ r y := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hasDerivAt_discountedValue_deriv n hn hσ hr v₀ y).deriv
    rw [discountedValue_eq_affine_phi n hn hσ hr v₀ y, hd1, hd2]
    have hode := phiSeries_ode n hn hσ r y
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    calc
      r * ((v₀ - (n : ℝ) * B * σ ^ 2 / r ^ 2) * phiSeries n σ r y +
          B / r * y + (n : ℝ) * B * σ ^ 2 / r ^ 2)
          = (v₀ - (n : ℝ) * B * σ ^ 2 / r ^ 2) * (r * phiSeries n σ r y) +
              B * y + (n : ℝ) * B * σ ^ 2 / r := by field_simp
      _ = (v₀ - (n : ℝ) * B * σ ^ 2 / r ^ 2) *
            (2 * σ ^ 2 * y * phiSeriesSecondDeriv n σ r y +
              (n : ℝ) * σ ^ 2 * phiSeriesDeriv n σ r y) +
            B * y + (n : ℝ) * B * σ ^ 2 / r := by rw [hode]
      _ = B * y +
            2 * σ ^ 2 * y *
              ((v₀ - (n : ℝ) * B * σ ^ 2 / r ^ 2) * phiSeriesSecondDeriv n σ r y) +
            (n : ℝ) * σ ^ 2 *
              ((v₀ - (n : ℝ) * B * σ ^ 2 / r ^ 2) * phiSeriesDeriv n σ r y + B / r) := by
            field_simp; ring

lemma hasDerivAt_freeBoundaryGap (n : ℕ) (hn : 0 < n) {B σ r y : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (hy : 0 ≤ y) :
    HasDerivAt (freeBoundaryGap n B σ r)
      ((B / r) * ((phiSeries n σ r y - 1) * phiSeriesSecondDeriv n σ r y /
        (phiSeriesDeriv n σ r y) ^ 2)) y := by
  have h1 : HasDerivAt (fun t : ℝ => phiSeries n σ r t - 1) (phiSeriesDeriv n σ r y) y :=
    (hasDerivAt_phiSeries n hn hσ r y).sub_const 1
  have h2 : HasDerivAt (phiSeriesDeriv n σ r) (phiSeriesSecondDeriv n σ r y) y :=
    hasDerivAt_phiSeriesDeriv n hn hσ r y
  have hd_ne : phiSeriesDeriv n σ r y ≠ 0 := (phiSeriesDeriv_pos n hn hσ hr hy).ne'
  have hquot := HasDerivAt.div h1 h2 hd_ne
  have hdiff := (hasDerivAt_id y).sub hquot
  have hmul := hdiff.const_mul (B / r)
  refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · unfold freeBoundaryGap
    simp
  · field_simp
    ring

lemma freeBoundaryGap_strictMonoOn (n : ℕ) (hn : 0 < n) {B σ r : ℝ}
    (hB : 0 < B) (hσ : 0 < σ) (hr : 0 < r) :
    StrictMonoOn (freeBoundaryGap n B σ r) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · intro y hy
    have hd := hasDerivAt_freeBoundaryGap n hn (B := B) hσ hr (Set.mem_Ici.mp hy)
    exact hd.continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    have hd := hasDerivAt_freeBoundaryGap n hn (B := B) hσ hr hy.le
    rw [hd.deriv]
    have h1 : 0 < phiSeries n σ r y - 1 := sub_pos.mpr (phiSeries_gt_one n hn hσ hr hy)
    have h2 : 0 < phiSeriesSecondDeriv n σ r y := phiSeriesSecondDeriv_pos n hn hσ hr hy.le
    have h3 : 0 < phiSeriesDeriv n σ r y := phiSeriesDeriv_pos n hn hσ hr hy.le
    positivity

lemma freeBoundaryGap_zero (n : ℕ) (B σ r : ℝ) : freeBoundaryGap n B σ r 0 = 0 := by
  simp [freeBoundaryGap, phiSeries_zero]

lemma freeBoundaryGap_lower_bound (n : ℕ) (hn : 0 < n) {B σ r : ℝ}
    (hB : 0 < B) (hσ : 0 < σ) (hr : 0 < r) :
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ y : ℝ, Y₀ ≤ y → (B / (2 * r)) * y ≤ freeBoundaryGap n B σ r y := by
  have ha1 : 0 < phiCoeff n σ r 1 := phiCoeff_pos n hn hσ hr 1
  have ha3 : 0 < phiCoeff n σ r 3 := phiCoeff_pos n hn hσ hr 3
  let Y₀ : ℝ := Real.sqrt (phiCoeff n σ r 1 / phiCoeff n σ r 3) + 1
  have hY₀ : 0 < Y₀ := by positivity
  refine ⟨Y₀, hY₀, fun y hy => ?_⟩
  have hy_pos : 0 < y := lt_of_lt_of_le hY₀ hy
  have hy_sq : phiCoeff n σ r 1 / phiCoeff n σ r 3 ≤ y ^ 2 := by
    have hsq_le : Real.sqrt (phiCoeff n σ r 1 / phiCoeff n σ r 3) ≤ y := by linarith
    have h0 : 0 ≤ Real.sqrt (phiCoeff n σ r 1 / phiCoeff n σ r 3) := Real.sqrt_nonneg _
    simpa [Real.sq_sqrt (div_pos ha1 ha3).le] using pow_le_pow_left₀ h0 hsq_le 2
  have h_sum1 : Summable (fun k : ℕ => phiCoeff n σ r k * y ^ k) :=
    summable_phiCoeff n hn hσ r y
  have h_sum2 : Summable (fun k : ℕ => ((k : ℝ) + 1) * phiCoeff n σ r (k + 1) * y ^ k) :=
    summable_phiCoeff_deriv n hn hσ r y
  have h_yderiv : y * phiSeriesDeriv n σ r y =
      ∑' k : ℕ, ((k : ℝ) + 1) * phiCoeff n σ r (k + 1) * y ^ (k + 1) := by
    unfold phiSeriesDeriv
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [pow_succ']
    ring
  have h_phi1 : phiSeries n σ r y - 1 =
      ∑' k : ℕ, phiCoeff n σ r (k + 1) * y ^ (k + 1) := by
    unfold phiSeries
    rw [← h_sum1.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    simp only [pow_zero, mul_one]
    rw [show phiCoeff n σ r 0 = 1 by rfl, add_sub_cancel_left]
  have h_diff_summable : Summable (fun k : ℕ =>
      (((k : ℝ) + 1) - 2) * phiCoeff n σ r (k + 1) * y ^ (k + 1)) := by
    have hA : Summable (fun k : ℕ => ((k : ℝ) + 1) * phiCoeff n σ r (k + 1) * y ^ (k + 1)) := by
      refine (h_sum2.mul_left y).congr fun k => ?_
      rw [pow_succ']
      ring
    have hB_sum : Summable (fun k : ℕ => 2 * (phiCoeff n σ r (k + 1) * y ^ (k + 1))) :=
      ((summable_nat_add_iff 1).2 h_sum1).mul_left 2
    refine (hA.sub hB_sum).congr fun k => ?_
    ring
  have h_ineq : 2 * (phiSeries n σ r y - 1) ≤ y * phiSeriesDeriv n σ r y := by
    rw [← sub_nonneg, h_yderiv, h_phi1, ← tsum_mul_left]
    have hB_sum : Summable (fun k : ℕ => 2 * (phiCoeff n σ r (k + 1) * y ^ (k + 1))) :=
      ((summable_nat_add_iff 1).2 h_sum1).mul_left 2
    have hA : Summable (fun k : ℕ => ((k : ℝ) + 1) * phiCoeff n σ r (k + 1) * y ^ (k + 1)) := by
      refine (h_sum2.mul_left y).congr fun k => ?_
      rw [pow_succ']
      ring
    rw [← hA.tsum_sub hB_sum]
    have h_eq : (fun k : ℕ =>
        ((k : ℝ) + 1) * phiCoeff n σ r (k + 1) * y ^ (k + 1) -
          2 * (phiCoeff n σ r (k + 1) * y ^ (k + 1))) =
        (fun k : ℕ => (((k : ℝ) + 1) - 2) * phiCoeff n σ r (k + 1) * y ^ (k + 1)) := by
      ext k
      ring
    rw [h_eq, ← h_diff_summable.sum_add_tsum_nat_add 3]
    have htail : 0 ≤ ∑' k : ℕ,
        ((((k + 3 : ℕ) : ℝ) + 1) - 2) * phiCoeff n σ r (k + 4) * y ^ (k + 4) := by
      refine tsum_nonneg fun k => ?_
      have hpos1 : (0 : ℝ) ≤ (((k + 3 : ℕ) : ℝ) + 1) - 2 := by
        push_cast
        linarith
      exact mul_nonneg (mul_nonneg hpos1 (phiCoeff_nonneg n hn hσ hr.le (k + 4)))
        (pow_nonneg hy_pos.le _)
    have hhead : 0 ≤ ∑ k ∈ Finset.range 3,
        (((k : ℝ) + 1) - 2) * phiCoeff n σ r (k + 1) * y ^ (k + 1) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have hcubic : 0 ≤ -(phiCoeff n σ r 1 * y) + phiCoeff n σ r 3 * y ^ 3 := by
        have hmul : phiCoeff n σ r 1 ≤ phiCoeff n σ r 3 * y ^ 2 := by
          rw [div_le_iff₀ ha3] at hy_sq
          linarith
        nlinarith [hy_pos]
      norm_num
      linarith
    linarith
  have hd_pos : 0 < phiSeriesDeriv n σ r y := phiSeriesDeriv_pos n hn hσ hr hy_pos.le
  have hdiv : (phiSeries n σ r y - 1) / phiSeriesDeriv n σ r y ≤ y / 2 := by
    rw [div_le_iff₀ hd_pos]
    linarith
  unfold freeBoundaryGap
  have hBr : 0 < B / r := div_pos hB hr
  have hgap : y / 2 ≤ y - (phiSeries n σ r y - 1) / phiSeriesDeriv n σ r y := by linarith
  calc
    (B / (2 * r)) * y = (B / r) * (y / 2) := by ring
    _ ≤ (B / r) * (y - (phiSeries n σ r y - 1) / phiSeriesDeriv n σ r y) :=
      mul_le_mul_of_nonneg_left hgap hBr.le

/-- **Proposition 2(b)**: For ALL `r > 0`, `ψ > 0`, `B > 0`, `σ > 0`, `n ≥ 1`,
there exists a unique smooth-pasting free boundary `ybar_r > 0` and reset value `v₀` such that
`discountedValue n B σ r v₀` satisfies value matching, smooth pasting, strict QVI on `[0, ybar_r)`,
and adjustment-region QVI on `(ybar_r, ∞)`. -/
theorem discounted_smooth_pasting_exists_unique (n : ℕ) (hn : 0 < n) {B σ ψ r : ℝ}
    (hB : 0 < B) (hσ : 0 < σ) (hψ : 0 < ψ) (hr : 0 < r) :
    ∃! ybarr : ℝ, 0 < ybarr ∧ freeBoundaryGap n B σ r ybarr = ψ ∧
      let v₀ := (n : ℝ) * B * σ ^ 2 / r ^ 2 - B / (r * phiSeriesDeriv n σ r ybarr)
      discountedValue n B σ r v₀ ybarr = v₀ + ψ ∧
      deriv (discountedValue n B σ r v₀) ybarr = 0 ∧
      (∀ y ∈ Ico (0 : ℝ) ybarr, discountedValue n B σ r v₀ y < v₀ + ψ) ∧
      (∀ y : ℝ, ybarr < y → r * (v₀ + ψ) < B * y) := by
  obtain ⟨Y₀, hY₀, hlower⟩ := freeBoundaryGap_lower_bound n hn hB hσ hr
  let Ymax : ℝ := max Y₀ (2 * r * ψ / B + 1)
  have hY₀_le : Y₀ ≤ Ymax := le_max_left _ _
  have hYmax_pos : 0 < Ymax := lt_of_lt_of_le hY₀ hY₀_le
  have hgap_Ymax : ψ < freeBoundaryGap n B σ r Ymax := by
    have h1 := hlower Ymax hY₀_le
    have h2 : (2 * r * ψ / B + 1) ≤ Ymax := le_max_right _ _
    have hBr : 0 < B / (2 * r) := by positivity
    have h3 : ψ < (B / (2 * r)) * Ymax := by
      have : ψ < (B / (2 * r)) * (2 * r * ψ / B + 1) := by
        have : (B / (2 * r)) * (2 * r * ψ / B + 1) = ψ + B / (2 * r) := by
          field_simp
        linarith
      exact lt_of_lt_of_le this (mul_le_mul_of_nonneg_left h2 hBr.le)
    linarith
  have hcont : ContinuousOn (freeBoundaryGap n B σ r) (Icc 0 Ymax) := by
    intro y hy
    exact (hasDerivAt_freeBoundaryGap n hn hσ hr hy.1).continuousAt.continuousWithinAt
  have hmem : ψ ∈ Icc (freeBoundaryGap n B σ r 0) (freeBoundaryGap n B σ r Ymax) := by
    rw [freeBoundaryGap_zero]
    exact ⟨hψ.le, hgap_Ymax.le⟩
  obtain ⟨ybarr, hybarr_Icc, hybarr_eq⟩ := intermediate_value_Icc hYmax_pos.le hcont hmem
  have hybarr_pos : 0 < ybarr := by
    rcases eq_or_lt_of_le hybarr_Icc.1 with h0 | hpos
    · exfalso
      rw [← h0, freeBoundaryGap_zero] at hybarr_eq
      linarith
    · exact hpos
  have hmono := freeBoundaryGap_strictMonoOn n hn hB hσ hr
  refine ⟨ybarr, ?_, ?_⟩
  · refine ⟨hybarr_pos, hybarr_eq, ?_⟩
    dsimp only
    let v₀ : ℝ := (n : ℝ) * B * σ ^ 2 / r ^ 2 - B / (r * phiSeriesDeriv n σ r ybarr)
    have hdiff_coeff : v₀ - (n : ℝ) * B * σ ^ 2 / r ^ 2 = -(B / (r * phiSeriesDeriv n σ r ybarr)) := by
      dsimp only [v₀]
      ring
    have hder_pos : 0 < phiSeriesDeriv n σ r ybarr := phiSeriesDeriv_pos n hn hσ hr hybarr_pos.le
    have h_vm : discountedValue n B σ r v₀ ybarr = v₀ + ψ := by
      rw [discountedValue_eq_affine_phi n hn hσ hr.ne' v₀ ybarr, hdiff_coeff]
      have hcalc : -(B / (r * phiSeriesDeriv n σ r ybarr)) * phiSeries n σ r ybarr +
          B / r * ybarr + (n : ℝ) * B * σ ^ 2 / r ^ 2 =
          v₀ + freeBoundaryGap n B σ r ybarr := by
        dsimp only [v₀, freeBoundaryGap]
        field_simp
        ring
      rw [hcalc, hybarr_eq]
    have h_sp : deriv (discountedValue n B σ r v₀) ybarr = 0 := by
      rw [(hasDerivAt_discountedValue n hn hσ hr.ne' v₀ ybarr).deriv, hdiff_coeff]
      field_simp
      ring
    have h_qvi_cont : ∀ y ∈ Ico (0 : ℝ) ybarr, discountedValue n B σ r v₀ y < v₀ + ψ := by
      intro y hy
      rw [← h_vm]
      have hderiv_pos : ∀ z ∈ Set.Ioo y ybarr, 0 < deriv (discountedValue n B σ r v₀) z := by
        intro z hz
        have hz_nonneg : 0 ≤ z := le_trans hy.1 hz.1.le
        rw [(hasDerivAt_discountedValue n hn hσ hr.ne' v₀ z).deriv, hdiff_coeff]
        have hz_deriv_pos : 0 < phiSeriesDeriv n σ r z := phiSeriesDeriv_pos n hn hσ hr hz_nonneg
        have h_lt_deriv : phiSeriesDeriv n σ r z < phiSeriesDeriv n σ r ybarr := by
          have hmono_d : StrictMonoOn (phiSeriesDeriv n σ r) (Ici 0) := by
            refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
            · intro w hw
              exact (hasDerivAt_phiSeriesDeriv n hn hσ r w).continuousAt.continuousWithinAt
            · intro w hw
              rw [interior_Ici] at hw
              rw [(hasDerivAt_phiSeriesDeriv n hn hσ r w).deriv]
              exact phiSeriesSecondDeriv_pos n hn hσ hr hw.le
          exact hmono_d hz_nonneg hybarr_pos.le hz.2
        have hquot_lt : phiSeriesDeriv n σ r z / phiSeriesDeriv n σ r ybarr < 1 :=
          (div_lt_one hder_pos).mpr h_lt_deriv
        have heq : -(B / (r * phiSeriesDeriv n σ r ybarr)) * phiSeriesDeriv n σ r z + B / r =
            (B / r) * (1 - phiSeriesDeriv n σ r z / phiSeriesDeriv n σ r ybarr) := by
          field_simp
          ring
        rw [heq]
        exact mul_pos (div_pos hB hr) (sub_pos.mpr hquot_lt)
      have hcont_v : ContinuousOn (discountedValue n B σ r v₀) (Icc y ybarr) := by
        intro z _
        exact (hasDerivAt_discountedValue n hn hσ hr.ne' v₀ z).continuousAt.continuousWithinAt
      exact strictMonoOn_of_deriv_pos (convex_Icc y ybarr) hcont_v
        (by simpa [interior_Icc] using hderiv_pos) (left_mem_Icc.mpr hy.2.le)
        (right_mem_Icc.mpr hy.2.le) hy.2
    have h_qvi_adj : ∀ y : ℝ, ybarr < y → r * (v₀ + ψ) < B * y := by
      intro y hy
      have hode := (discounted_hjb_power_series n hn (B := B) hσ hr.ne' v₀).2.2 ybarr
      rw [h_vm, h_sp, mul_zero, add_zero] at hode
      have h2_neg : iteratedDeriv 2 (discountedValue n B σ r v₀) ybarr < 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one,
          (hasDerivAt_discountedValue_deriv n hn hσ hr.ne' v₀ ybarr).deriv, hdiff_coeff]
        have hsec_pos : 0 < phiSeriesSecondDeriv n σ r ybarr :=
          phiSeriesSecondDeriv_pos n hn hσ hr hybarr_pos.le
        have hpos : 0 < (B / (r * phiSeriesDeriv n σ r ybarr)) * phiSeriesSecondDeriv n σ r ybarr :=
          mul_pos (div_pos hB (mul_pos hr hder_pos)) hsec_pos
        linarith
      have h_at_bd : r * (v₀ + ψ) < B * ybarr := by
        have hmul_neg : 2 * σ ^ 2 * ybarr * iteratedDeriv 2 (discountedValue n B σ r v₀) ybarr < 0 :=
          mul_neg_of_pos_of_neg (by positivity) h2_neg
        linarith
      exact lt_trans h_at_bd (mul_lt_mul_of_pos_left hy hB)
    exact ⟨h_vm, h_sp, h_qvi_cont, h_qvi_adj⟩
  · intro y' ⟨hy'_pos, hy'_eq, _⟩
    exact hmono.injOn hy'_pos.le hybarr_pos.le (hy'_eq.trans hybarr_eq.symm)

/-- The unique discounted smooth-pasting free boundary `ybar_r(n)` for `r > 0`. -/
noncomputable def discountedThreshold (n : ℕ) (B σ ψ r : ℝ) : ℝ :=
  if h : 0 < n ∧ 0 < B ∧ 0 < σ ∧ 0 < ψ ∧ 0 < r then
    Classical.choose (discounted_smooth_pasting_exists_unique n h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  else 0

lemma discountedThreshold_spec (n : ℕ) (hn : 0 < n) {B σ ψ r : ℝ}
    (hB : 0 < B) (hσ : 0 < σ) (hψ : 0 < ψ) (hr : 0 < r) :
    0 < discountedThreshold n B σ ψ r ∧
      freeBoundaryGap n B σ r (discountedThreshold n B σ ψ r) = ψ := by
  have hcond : 0 < n ∧ 0 < B ∧ 0 < σ ∧ 0 < ψ ∧ 0 < r := ⟨hn, hB, hσ, hψ, hr⟩
  simp only [discountedThreshold, hcond, ↓reduceDIte]
  have hspec := (Classical.choose_spec
    (discounted_smooth_pasting_exists_unique n hn hB hσ hψ hr)).1
  exact ⟨hspec.1, hspec.2.1⟩

lemma phiTildeCoeff_nonneg (n : ℕ) (hn : 0 < n) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r) :
    ∀ k : ℕ, 0 ≤ phiTildeCoeff n σ r k
  | 0 => by
      rw [phiTildeCoeff]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      positivity
  | k + 1 => by
      rw [phiTildeCoeff]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      exact mul_nonneg (by positivity) (phiTildeCoeff_nonneg n hn hσ hr k)

lemma phiTildeCoeff_mul_r (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) (r : ℝ) :
    ∀ k : ℕ, r * phiTildeCoeff n σ r k = phiCoeff n σ r (k + 1)
  | 0 => by
      rw [phiTildeCoeff, phiCoeff]
      rw [show phiCoeff n σ r 0 = 1 by rfl]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
      simp only [Nat.cast_zero, zero_add, mul_one, mul_zero, add_zero]
      field_simp
  | k + 1 => by
      have ih := phiTildeCoeff_mul_r n hn hσ r k
      rw [phiTildeCoeff]
      conv_rhs => rw [phiCoeff]
      have h1 : r * ((r / (σ ^ 2 * ((k : ℝ) + 2) * ((n : ℝ) + 2 * ((k : ℝ) + 1)))) *
          phiTildeCoeff n σ r k) =
          (r / (σ ^ 2 * ((k : ℝ) + 2) * ((n : ℝ) + 2 * ((k : ℝ) + 1)))) *
            (r * phiTildeCoeff n σ r k) := by ring
      rw [h1, ih]
      push_cast
      ring

lemma phiTildeCoeff_le (n : ℕ) (hn : 0 < n) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r) :
    ∀ k : ℕ, phiTildeCoeff n σ r k ≤ (1 / σ ^ 2) * ((r / σ ^ 2) ^ k / ((k + 1).factorial : ℝ))
  | 0 => by
      rw [phiTildeCoeff]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : 1 / ((n : ℝ) * σ ^ 2) ≤ 1 / σ ^ 2 := by
        exact div_le_div_of_nonneg_left zero_le_one (pow_pos hσ 2)
          (by simpa using mul_le_mul_of_nonneg_right hn1 (pow_nonneg hσ.le 2))
      simpa using h1
  | k + 1 => by
      have ih := phiTildeCoeff_le n hn hσ hr k
      rw [phiTildeCoeff]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 2 * ((k : ℝ) + 1) := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hstep : r / (σ ^ 2 * ((k : ℝ) + 2) * ((n : ℝ) + 2 * ((k : ℝ) + 1))) ≤
          r / (σ ^ 2 * ((k : ℝ) + 2)) :=
        div_le_div_of_nonneg_left hr (by positivity)
          (by simpa using mul_le_mul_of_nonneg_left hn1 (by positivity : 0 ≤ σ ^ 2 * ((k : ℝ) + 2)))
      calc
        r / (σ ^ 2 * ((k : ℝ) + 2) * ((n : ℝ) + 2 * ((k : ℝ) + 1))) * phiTildeCoeff n σ r k
            ≤ (r / (σ ^ 2 * ((k : ℝ) + 2))) *
                ((1 / σ ^ 2) * ((r / σ ^ 2) ^ k / ((k + 1).factorial : ℝ))) :=
              mul_le_mul hstep ih (phiTildeCoeff_nonneg n hn hσ hr k) (by positivity)
        _ = (1 / σ ^ 2) * ((r / σ ^ 2) ^ (k + 1) / ((k + 2).factorial : ℝ)) := by
              rw [show r / (σ ^ 2 * ((k : ℝ) + 2)) = (r / σ ^ 2) / ((k + 2 : ℕ) : ℝ) by
                    push_cast; rw [div_div],
                ← mul_assoc, mul_comm ((r / σ ^ 2) / ((k + 2 : ℕ) : ℝ)), mul_assoc,
                div_mul_div_comm, ← pow_succ' (r / σ ^ 2) k, ← Nat.cast_mul,
                show (k + 2) * (k + 1).factorial = (k + 2).factorial from
                  Nat.factorial_succ (k + 1) |>.symm]

lemma phiTildeDeriv_mul_r (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) (r y : ℝ) :
    r * phiTildeDeriv n σ r y = phiSeriesDeriv n σ r y := by
  unfold phiTildeDeriv phiSeriesDeriv
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  calc
    r * (((k : ℝ) + 1) * phiTildeCoeff n σ r k * y ^ k)
        = ((k : ℝ) + 1) * (r * phiTildeCoeff n σ r k) * y ^ k := by ring
    _ = ((k : ℝ) + 1) * phiCoeff n σ r (k + 1) * y ^ k := by
        rw [phiTildeCoeff_mul_r n hn hσ r k]

lemma phiPsi_mul_r_sq (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) (r y : ℝ) :
    r ^ 2 * phiPsi n σ r y = y * phiSeriesDeriv n σ r y - (phiSeries n σ r y - 1) := by
  have h1 : Summable (fun k : ℕ => phiCoeff n σ r k * y ^ k) :=
    summable_phiCoeff n hn hσ r y
  have h2 : Summable (fun k : ℕ => ((k : ℝ) + 1) * phiCoeff n σ r (k + 1) * y ^ k) :=
    summable_phiCoeff_deriv n hn hσ r y
  have hA : Summable (fun k : ℕ => ((k : ℝ) + 1) * phiCoeff n σ r (k + 1) * y ^ (k + 1)) := by
    refine (h2.mul_left y).congr fun k => ?_
    rw [pow_succ']
    ring
  have hB : Summable (fun k : ℕ => phiCoeff n σ r (k + 1) * y ^ (k + 1)) :=
    (summable_nat_add_iff 1).2 h1
  have hsub : y * phiSeriesDeriv n σ r y - (phiSeries n σ r y - 1) =
      ∑' k : ℕ, (k : ℝ) * phiCoeff n σ r (k + 1) * y ^ (k + 1) := by
    unfold phiSeriesDeriv phiSeries
    rw [← tsum_mul_left, ← h1.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    simp only [pow_zero, mul_one]
    rw [show phiCoeff n σ r 0 = 1 by rfl, add_sub_cancel_left]
    have hA' : (∑' k : ℕ, y * (((k : ℝ) + 1) * phiCoeff n σ r (k + 1) * y ^ k)) =
        ∑' k : ℕ, ((k : ℝ) + 1) * phiCoeff n σ r (k + 1) * y ^ (k + 1) := by
      refine tsum_congr fun k => ?_
      rw [pow_succ']
      ring
    rw [hA', ← hA.tsum_sub hB]
    refine tsum_congr fun k => ?_
    ring
  have hshift : Summable (fun k : ℕ => (k : ℝ) * phiCoeff n σ r (k + 1) * y ^ (k + 1)) := by
    refine (hA.sub hB).congr fun k => ?_
    ring
  rw [hsub, ← hshift.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  unfold phiPsi
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  unfold phiPsiCoeff
  have hmul : r ^ 2 *
      (((k : ℝ) + 1) / (σ ^ 2 * ((k : ℝ) + 2) * ((n : ℝ) + 2 * ((k : ℝ) + 1))) *
        phiTildeCoeff n σ r k * y ^ (k + 2)) =
      ((k : ℝ) + 1) *
        ((r / (σ ^ 2 * ((k : ℝ) + 2) * ((n : ℝ) + 2 * ((k : ℝ) + 1)))) *
          (r * phiTildeCoeff n σ r k)) * y ^ (k + 2) := by
    ring
  rw [hmul, phiTildeCoeff_mul_r n hn hσ r k]
  have hphi : r / (σ ^ 2 * ((k : ℝ) + 2) * ((n : ℝ) + 2 * ((k : ℝ) + 1))) *
      phiCoeff n σ r (k + 1) = phiCoeff n σ r (k + 2) := by
    conv_rhs => rw [phiCoeff]
    push_cast
    ring
  rw [hphi]
  push_cast
  ring

lemma freeBoundaryGap_eq_rescaled (n : ℕ) (hn : 0 < n) {B σ r : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) {y : ℝ} (hy : 0 ≤ y) :
    freeBoundaryGap n B σ r y = B * phiPsi n σ r y / phiTildeDeriv n σ r y := by
  have hd_pos : 0 < phiSeriesDeriv n σ r y := phiSeriesDeriv_pos n hn hσ hr hy
  have htd_ne : phiTildeDeriv n σ r y ≠ 0 := by
    intro hzero
    have heq := phiTildeDeriv_mul_r n hn hσ r y
    rw [hzero, mul_zero] at heq
    exact hd_pos.ne' heq.symm
  unfold freeBoundaryGap
  have h1 : y - (phiSeries n σ r y - 1) / phiSeriesDeriv n σ r y =
      (y * phiSeriesDeriv n σ r y - (phiSeries n σ r y - 1)) / phiSeriesDeriv n σ r y := by
    field_simp
  rw [h1, ← phiPsi_mul_r_sq n hn hσ r y, ← phiTildeDeriv_mul_r n hn hσ r y]
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp

lemma summable_phiTildeDeriv (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ)
    {r : ℝ} (hr : 0 ≤ r) (y : ℝ) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * phiTildeCoeff n σ r k * y ^ k) := by
  have hbound : Summable (fun k : ℕ =>
      (1 / σ ^ 2) * (((r / σ ^ 2 * |y|) ^ k) / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ((r / σ ^ 2) * |y|)).mul_left (1 / σ ^ 2)
  refine Summable.of_norm_bounded hbound ?_
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
    abs_of_nonneg (phiTildeCoeff_nonneg n hn hσ hr k), abs_pow]
  have hle := phiTildeCoeff_le n hn hσ hr k
  have hk_mul : ((k : ℝ) + 1) * phiTildeCoeff n σ r k ≤
      (1 / σ ^ 2) * ((r / σ ^ 2) ^ k / (k.factorial : ℝ)) := by
    calc
      ((k : ℝ) + 1) * phiTildeCoeff n σ r k
          ≤ ((k : ℝ) + 1) * ((1 / σ ^ 2) * ((r / σ ^ 2) ^ k / ((k + 1).factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (1 / σ ^ 2) * ((r / σ ^ 2) ^ k / (k.factorial : ℝ)) := by
            rw [Nat.factorial_succ]
            push_cast
            have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
            have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            field_simp
  calc
    ((k : ℝ) + 1) * phiTildeCoeff n σ r k * |y| ^ k
        ≤ ((1 / σ ^ 2) * ((r / σ ^ 2) ^ k / (k.factorial : ℝ))) * |y| ^ k :=
          mul_le_mul_of_nonneg_right hk_mul (pow_nonneg (abs_nonneg y) k)
    _ = (1 / σ ^ 2) * ((r / σ ^ 2 * |y|) ^ k / (k.factorial : ℝ)) := by
          rw [mul_pow]
          ring

lemma summable_phiPsi (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ)
    {r : ℝ} (hr : 0 ≤ r) (y : ℝ) :
    Summable (fun k : ℕ => phiPsiCoeff n σ r k * y ^ (k + 2)) := by
  have hbound : Summable (fun k : ℕ =>
      (y ^ 2 / σ ^ 4) * (((r / σ ^ 2 * |y|) ^ k) / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ((r / σ ^ 2) * |y|)).mul_left (y ^ 2 / σ ^ 4)
  refine Summable.of_norm_bounded hbound ?_
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_add, pow_two]
  have hle := phiTildeCoeff_le n hn hσ hr k
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 2 * ((k : ℝ) + 1) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hcoeff_nonneg : 0 ≤ phiPsiCoeff n σ r k := by
    unfold phiPsiCoeff
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact mul_nonneg (by positivity) (phiTildeCoeff_nonneg n hn hσ hr k)
  rw [abs_of_nonneg hcoeff_nonneg]
  have hcoeff_le : phiPsiCoeff n σ r k ≤ (1 / σ ^ 4) * ((r / σ ^ 2) ^ k / (k.factorial : ℝ)) := by
    unfold phiPsiCoeff
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hden_ge : σ ^ 2 * ((k : ℝ) + 2) ≤
        σ ^ 2 * ((k : ℝ) + 2) * ((n : ℝ) + 2 * ((k : ℝ) + 1)) := by
      have hpos : 0 ≤ σ ^ 2 * ((k : ℝ) + 2) := by positivity
      simpa using mul_le_mul_of_nonneg_left hn1 hpos
    have hfac_le : ((k : ℝ) + 1) / (σ ^ 2 * ((k : ℝ) + 2) * ((n : ℝ) + 2 * ((k : ℝ) + 1))) ≤
        ((k : ℝ) + 1) / (σ ^ 2 * ((k : ℝ) + 2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    have hle1 : ((k : ℝ) + 1) / (σ ^ 2 * ((k : ℝ) + 2)) * phiTildeCoeff n σ r k ≤
        (((k : ℝ) + 1) / (σ ^ 2 * ((k : ℝ) + 2))) *
          ((1 / σ ^ 2) * ((r / σ ^ 2) ^ k / ((k + 1).factorial : ℝ))) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have hle2 : (((k : ℝ) + 1) / (σ ^ 2 * ((k : ℝ) + 2))) *
          ((1 / σ ^ 2) * ((r / σ ^ 2) ^ k / ((k + 1).factorial : ℝ))) ≤
        (1 / σ ^ 4) * ((r / σ ^ 2) ^ k / (k.factorial : ℝ)) := by
      rw [Nat.factorial_succ]
      push_cast
      have hterm : (((k : ℝ) + 1) / (σ ^ 2 * ((k : ℝ) + 2))) *
          ((1 / σ ^ 2) * ((r / σ ^ 2) ^ k / (((k : ℝ) + 1) * (k.factorial : ℝ)))) =
          ((1 / σ ^ 4) * ((r / σ ^ 2) ^ k / (k.factorial : ℝ))) * (1 / ((k : ℝ) + 2)) := by
        have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
        have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp
      rw [hterm]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact le_trans (mul_le_mul_of_nonneg_right hfac_le (phiTildeCoeff_nonneg n hn hσ hr k))
      (le_trans hle1 hle2)
  calc
    phiPsiCoeff n σ r k * (|y| ^ k * (|y| * |y|))
        ≤ ((1 / σ ^ 4) * ((r / σ ^ 2) ^ k / (k.factorial : ℝ))) * (|y| ^ k * (|y| * |y|)) :=
          mul_le_mul_of_nonneg_right hcoeff_le (by positivity)
    _ = (y ^ 2 / σ ^ 4) * ((r / σ ^ 2 * |y|) ^ k / (k.factorial : ℝ)) := by
          rw [← sq, sq_abs, mul_pow]
          ring

lemma tendsto_phiTildeDeriv_at_zero (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun r : ℝ => phiTildeDeriv n σ r y) (𝓝[>] 0) (𝓝 (1 / ((n : ℝ) * σ ^ 2))) := by
  have hbound : ∀ r : ℝ, 0 < r → r ≤ 1 →
      |phiTildeDeriv n σ r y - 1 / ((n : ℝ) * σ ^ 2)| ≤
        r * (y / σ ^ 4 * Real.exp (y / σ ^ 2)) := by
    intro r hr0 hr1
    have hsum := summable_phiTildeDeriv n hn hσ hr0.le y
    unfold phiTildeDeriv
    rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    simp only [Nat.cast_zero, zero_add, one_mul, pow_zero, mul_one]
    rw [show phiTildeCoeff n σ r 0 = 1 / ((n : ℝ) * σ ^ 2) by rfl, add_sub_cancel_left]
    have hnonneg : 0 ≤ ∑' k : ℕ,
        (((k + 1 : ℕ) : ℝ) + 1) * phiTildeCoeff n σ r (k + 1) * y ^ (k + 1) :=
      tsum_nonneg fun k =>
        mul_nonneg (mul_nonneg (by positivity) (phiTildeCoeff_nonneg n hn hσ hr0.le (k + 1)))
          (pow_nonneg hy _)
    rw [abs_of_nonneg hnonneg]
    have hsum_tail : Summable (fun k : ℕ =>
        (((k + 1 : ℕ) : ℝ) + 1) * phiTildeCoeff n σ r (k + 1) * y ^ (k + 1)) :=
      (summable_nat_add_iff 1).2 hsum
    have hsum_exp : Summable (fun k : ℕ =>
        r * (y / σ ^ 4) * ((y / σ ^ 2) ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (y / σ ^ 2)).mul_left (r * (y / σ ^ 4))
    have hterm_le : ∀ k : ℕ,
        (((k + 1 : ℕ) : ℝ) + 1) * phiTildeCoeff n σ r (k + 1) * y ^ (k + 1) ≤
          r * (y / σ ^ 4) * ((y / σ ^ 2) ^ k / (k.factorial : ℝ)) := by
      intro k
      have hle := phiTildeCoeff_le n hn hσ hr0.le (k + 1)
      have h1 : (((k + 1 : ℕ) : ℝ) + 1) * phiTildeCoeff n σ r (k + 1) ≤
          (1 / σ ^ 2) * ((r / σ ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
        calc
          (((k + 1 : ℕ) : ℝ) + 1) * phiTildeCoeff n σ r (k + 1)
              ≤ (((k + 1 : ℕ) : ℝ) + 1) *
                  ((1 / σ ^ 2) * ((r / σ ^ 2) ^ (k + 1) / (((k + 1) + 1).factorial : ℝ))) :=
                mul_le_mul_of_nonneg_left hle (by positivity)
          _ = (1 / σ ^ 2) * ((r / σ ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
                rw [Nat.factorial_succ (k + 1)]
                push_cast
                have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
                have hkfac : ((k + 1).factorial : ℝ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
                field_simp
      have hpow_le : r ^ (k + 1) ≤ r := by
        rw [pow_succ']
        exact mul_le_of_le_one_right hr0.le (pow_le_one₀ hr0.le hr1)
      have hfac_le : ((k.factorial : ℝ)) ≤ ((k + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ k)
      have h2 : (1 / σ ^ 2) * ((r / σ ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) * y ^ (k + 1) ≤
          r * (y / σ ^ 4) * ((y / σ ^ 2) ^ k / (k.factorial : ℝ)) := by
        have hr_pow : (r / σ ^ 2) ^ (k + 1) = r ^ (k + 1) / (σ ^ 2) ^ (k + 1) := div_pow _ _ _
        rw [hr_pow]
        have hinv : (1 : ℝ) / ((k + 1).factorial : ℝ) ≤ 1 / (k.factorial : ℝ) :=
          one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac_le
        have hstep1 : (1 / σ ^ 2) * (r ^ (k + 1) / (σ ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) * y ^ (k + 1) ≤
            (1 / σ ^ 2) * (r / (σ ^ 2) ^ (k + 1) / (k.factorial : ℝ)) * y ^ (k + 1) := by
          gcongr
        refine le_trans hstep1 (le_of_eq ?_)
        rw [pow_succ, pow_succ, div_pow]
        have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
        have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp
        ring
      exact le_trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg hy _)) h2
    calc
      ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + 1) * phiTildeCoeff n σ r (k + 1) * y ^ (k + 1)
          ≤ ∑' k : ℕ, r * (y / σ ^ 4) * ((y / σ ^ 2) ^ k / (k.factorial : ℝ)) :=
            hsum_tail.tsum_le_tsum hterm_le hsum_exp
      _ = r * (y / σ ^ 4 * Real.exp (y / σ ^ 2)) := by
            rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
            ring
  have hzero : Tendsto (fun r : ℝ => r * (y / σ ^ 4 * Real.exp (y / σ ^ 2)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ))).mul_const
      (y / σ ^ 4 * Real.exp (y / σ ^ 2))
  have hdiff_lim : Tendsto (fun r : ℝ => |phiTildeDeriv n σ r y - 1 / ((n : ℝ) * σ ^ 2)|)
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iic_mem_nhds (zero_lt_one' ℝ))] with r hr0 hr1
    exact hbound r hr0 hr1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using hdiff_lim

lemma tendsto_phiPsi_at_zero (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun r : ℝ => phiPsi n σ r y) (𝓝[>] 0)
      (𝓝 (y ^ 2 / (2 * (n : ℝ) * ((n : ℝ) + 2) * σ ^ 4))) := by
  let c0 : ℝ := y ^ 2 / (2 * (n : ℝ) * ((n : ℝ) + 2) * σ ^ 4)
  have hbound : ∀ r : ℝ, 0 < r → r ≤ 1 →
      |phiPsi n σ r y - c0| ≤ r * (y ^ 3 / σ ^ 6 * Real.exp (y / σ ^ 2)) := by
    intro r hr0 hr1
    have hsum := summable_phiPsi n hn hσ hr0.le y
    unfold phiPsi
    rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    have h0_eq : phiPsiCoeff n σ r 0 * y ^ (0 + 2) = c0 := by
      unfold phiPsiCoeff phiTildeCoeff
      simp only [Nat.cast_zero, zero_add, mul_one, c0]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
      have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
      field_simp
    rw [h0_eq, add_sub_cancel_left]
    have hnonneg : 0 ≤ ∑' k : ℕ, phiPsiCoeff n σ r (k + 1) * y ^ ((k + 1) + 2) := by
      refine tsum_nonneg fun k => mul_nonneg ?_ (pow_nonneg hy _)
      unfold phiPsiCoeff
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      exact mul_nonneg (by positivity) (phiTildeCoeff_nonneg n hn hσ hr0.le (k + 1))
    rw [abs_of_nonneg hnonneg]
    have hsum_tail : Summable (fun k : ℕ => phiPsiCoeff n σ r (k + 1) * y ^ ((k + 1) + 2)) :=
      (summable_nat_add_iff 1).2 hsum
    have hsum_exp : Summable (fun k : ℕ =>
        r * (y ^ 3 / σ ^ 6) * ((y / σ ^ 2) ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (y / σ ^ 2)).mul_left (r * (y ^ 3 / σ ^ 6))
    have hterm_le : ∀ k : ℕ, phiPsiCoeff n σ r (k + 1) * y ^ ((k + 1) + 2) ≤
        r * (y ^ 3 / σ ^ 6) * ((y / σ ^ 2) ^ k / (k.factorial : ℝ)) := by
      intro k
      have hle := phiTildeCoeff_le n hn hσ hr0.le (k + 1)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 2 * (((k + 1 : ℕ) : ℝ) + 1) := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hpsi_le : phiPsiCoeff n σ r (k + 1) ≤
          (1 / σ ^ 4) * ((r / σ ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
        unfold phiPsiCoeff
        have hden_ge : σ ^ 2 * (((k + 1 : ℕ) : ℝ) + 2) ≤
            σ ^ 2 * (((k + 1 : ℕ) : ℝ) + 2) * ((n : ℝ) + 2 * (((k + 1 : ℕ) : ℝ) + 1)) := by
          have hpos : 0 ≤ σ ^ 2 * (((k + 1 : ℕ) : ℝ) + 2) := by positivity
          simpa using mul_le_mul_of_nonneg_left hn1 hpos
        have hfac_le : (((k + 1 : ℕ) : ℝ) + 1) /
              (σ ^ 2 * (((k + 1 : ℕ) : ℝ) + 2) * ((n : ℝ) + 2 * (((k + 1 : ℕ) : ℝ) + 1))) ≤
            (((k + 1 : ℕ) : ℝ) + 1) / (σ ^ 2 * (((k + 1 : ℕ) : ℝ) + 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        have h1 : phiPsiCoeff n σ r (k + 1) ≤
            ((((k + 1 : ℕ) : ℝ) + 1) / (σ ^ 2 * (((k + 1 : ℕ) : ℝ) + 2))) *
              ((1 / σ ^ 2) * ((r / σ ^ 2) ^ (k + 1) / (((k + 1) + 1).factorial : ℝ))) :=
          le_trans (mul_le_mul_of_nonneg_right hfac_le (phiTildeCoeff_nonneg n hn hσ hr0.le (k + 1)))
            (mul_le_mul_of_nonneg_left hle (by positivity))
        refine le_trans h1 ?_
        rw [Nat.factorial_succ (k + 1)]
        push_cast
        have hterm : ((((k : ℝ) + 1 + 1) / (σ ^ 2 * ((k : ℝ) + 1 + 2))) *
            ((1 / σ ^ 2) * ((r / σ ^ 2) ^ (k + 1) / (((k : ℝ) + 1 + 1) * ((k + 1).factorial : ℝ))))) =
            ((1 / σ ^ 4) * ((r / σ ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ))) *
              (1 / ((k : ℝ) + 1 + 2)) := by
          have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
          have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
          have hk3 : (k : ℝ) + 1 + 2 ≠ 0 := by positivity
          have hkfac : ((k + 1).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
          field_simp
        rw [hterm]
        refine mul_le_of_le_one_right (by positivity) ?_
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hpow_le : r ^ (k + 1) ≤ r := by
        rw [pow_succ']
        exact mul_le_of_le_one_right hr0.le (pow_le_one₀ hr0.le hr1)
      have hfac_le : ((k.factorial : ℝ)) ≤ ((k + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ k)
      have h1 : phiPsiCoeff n σ r (k + 1) * y ^ ((k + 1) + 2) ≤
          ((1 / σ ^ 4) * ((r / σ ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ))) * y ^ ((k + 1) + 2) :=
        mul_le_mul_of_nonneg_right hpsi_le (pow_nonneg hy _)
      refine le_trans h1 ?_
      have hr_pow : (r / σ ^ 2) ^ (k + 1) = r ^ (k + 1) / (σ ^ 2) ^ (k + 1) := div_pow _ _ _
      rw [hr_pow]
      have hinv : (1 : ℝ) / ((k + 1).factorial : ℝ) ≤ 1 / (k.factorial : ℝ) :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac_le
      have hstep : (1 / σ ^ 4) * (r ^ (k + 1) / (σ ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
            y ^ ((k + 1) + 2) ≤
          (1 / σ ^ 4) * (r / (σ ^ 2) ^ (k + 1) / (k.factorial : ℝ)) * y ^ ((k + 1) + 2) := by
        gcongr
      refine le_trans hstep (le_of_eq ?_)
      rw [pow_add, pow_succ, div_pow]
      have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
      have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
      ring
    calc
      ∑' k : ℕ, phiPsiCoeff n σ r (k + 1) * y ^ ((k + 1) + 2)
          ≤ ∑' k : ℕ, r * (y ^ 3 / σ ^ 6) * ((y / σ ^ 2) ^ k / (k.factorial : ℝ)) :=
            hsum_tail.tsum_le_tsum hterm_le hsum_exp
      _ = r * (y ^ 3 / σ ^ 6 * Real.exp (y / σ ^ 2)) := by
            rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
            ring
  have hzero : Tendsto (fun r : ℝ => r * (y ^ 3 / σ ^ 6 * Real.exp (y / σ ^ 2)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ))).mul_const
      (y ^ 3 / σ ^ 6 * Real.exp (y / σ ^ 2))
  have hdiff_lim : Tendsto (fun r : ℝ => |phiPsi n σ r y - c0|) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iic_mem_nhds (zero_lt_one' ℝ))] with r hr0 hr1
    exact hbound r hr0 hr1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using hdiff_lim

lemma tendsto_freeBoundaryGap_at_zero (n : ℕ) (hn : 0 < n) {B σ : ℝ}
    (hσ : 0 < σ) {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun r : ℝ => freeBoundaryGap n B σ r y) (𝓝[>] 0)
      (𝓝 (B * y ^ 2 / (2 * ((n : ℝ) + 2) * σ ^ 2))) := by
  have heq : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      freeBoundaryGap n B σ r y = B * phiPsi n σ r y / phiTildeDeriv n σ r y := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact freeBoundaryGap_eq_rescaled n hn hσ hr hy
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have hnum := (tendsto_phiPsi_at_zero n hn hσ hy).const_mul B
  have hden := tendsto_phiTildeDeriv_at_zero n hn hσ hy
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden_ne : 1 / ((n : ℝ) * σ ^ 2) ≠ 0 := by positivity
  have hdiv := hnum.div hden hden_ne
  convert hdiv using 1
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
  have hσ2_ne : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  field_simp

/-- **Proposition 2(c)**: As the discount rate `r → 0⁺`, the unique discounted
smooth-pasting free boundary `ybar_r(n)` converges to the ergodic threshold `ybar(n)`. -/
theorem discounted_threshold_tendsto_ergodic (n : ℕ) (hn : 0 < n) {B σ ψ : ℝ}
    (hB : 0 < B) (hσ : 0 < σ) (hψ : 0 < ψ) :
    Tendsto (fun r : ℝ => discountedThreshold n B σ ψ r) (𝓝[>] 0)
      (𝓝 (ergodicThreshold n B σ ψ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ybar := ergodicThreshold n B σ ψ
  have hybar_pos : 0 < ybar := ergodicThreshold_pos n hB hσ hψ
  let δ := min (ε / 2) (ybar / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hybar_pos)
  let y₁ := ybar - δ
  let y₂ := ybar + δ
  have hy₁_pos : 0 < y₁ := by
    dsimp only [y₁, δ]
    linarith [min_le_right (ε / 2) (ybar / 2)]
  have hy₂_pos : 0 < y₂ := by positivity
  have hybar_sq : ybar ^ 2 = 2 * ((n : ℝ) + 2) * ψ * σ ^ 2 / B := ergodicThreshold_sq n hB hσ hψ
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hF0_eq : B * ybar ^ 2 / (2 * ((n : ℝ) + 2) * σ ^ 2) = ψ := by
    rw [hybar_sq]
    field_simp
  have hF1_lt : B * y₁ ^ 2 / (2 * ((n : ℝ) + 2) * σ ^ 2) < ψ := by
    rw [← hF0_eq]
    have hsq : y₁ ^ 2 < ybar ^ 2 := by nlinarith [hy₁_pos, hybar_pos]
    gcongr
  have hF2_gt : ψ < B * y₂ ^ 2 / (2 * ((n : ℝ) + 2) * σ ^ 2) := by
    rw [← hF0_eq]
    have hsq : ybar ^ 2 < y₂ ^ 2 := by nlinarith [hybar_pos, hy₂_pos]
    gcongr
  have hlim1 := tendsto_freeBoundaryGap_at_zero n hn (B := B) hσ hy₁_pos.le
  have hlim2 := tendsto_freeBoundaryGap_at_zero n hn (B := B) hσ hy₂_pos.le
  have hev1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), freeBoundaryGap n B σ r y₁ < ψ :=
    hlim1.eventually (gt_mem_nhds hF1_lt)
  have hev2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ψ < freeBoundaryGap n B σ r y₂ :=
    hlim2.eventually (lt_mem_nhds hF2_gt)
  filter_upwards [self_mem_nhdsWithin, hev1, hev2] with r hr hlt hgt
  obtain ⟨hybarr_pos, hybarr_eq⟩ := discountedThreshold_spec n hn hB hσ hψ hr
  have hmono := freeBoundaryGap_strictMonoOn n hn hB hσ hr
  have h_lower : y₁ < discountedThreshold n B σ ψ r := by
    by_contra! hle
    have hgle : freeBoundaryGap n B σ r (discountedThreshold n B σ ψ r) ≤
        freeBoundaryGap n B σ r y₁ := hmono.monotoneOn hybarr_pos.le hy₁_pos.le hle
    linarith
  have h_upper : discountedThreshold n B σ ψ r < y₂ := by
    by_contra! hle
    have hgle : freeBoundaryGap n B σ r y₂ ≤
        freeBoundaryGap n B σ r (discountedThreshold n B σ ψ r) :=
      hmono.monotoneOn hy₂_pos.le hybarr_pos.le hle
    linarith
  rw [Real.dist_eq, abs_lt]
  have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  constructor <;> linarith

end Proposition2

end AlvarezLippiMenuCost

