/-
Copyright (c) 2026 Alvarez-Lippi 2014 Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Marginal Price-Change Distribution, Kurtosis & Gaussian Limit (Proposition 5)

Formalization of Proposition 5 of Alvarez & Lippi (2014),
"Price Setting with Menu Cost for Multiproduct Firms" (*Econometrica* 82(1): 89–135):

- Exact marginal distribution of a single product's price change `Δp_i` conditional on
  `‖Δp‖^2 = ybar`:
  - `n = 1` (Golosov–Lucas): symmetric two-point measure at `±√ybar`;
  - `n ≥ 2`: sphere-projection Beta density
    `f_n(x) = (1 / (√ybar * B(1/2, (n-1)/2))) * (1 - x^2 / ybar)^((n - 3)/2)`
    supported on `[-√ybar, √ybar]`.
- `price_change_density_integrates_one`, `price_change_second_moment`,
  `price_change_fourth_moment`, `price_change_kurtosis`:
  Total mass `1`, exact 2nd moment `ybar / n`, exact 4th moment `(3 * ybar^2) / (n * (n + 2))`,
  and exact Alvarez–Lippi kurtosis formula `Kurt(Δp_i) = (3 * n) / (n + 2)` for all `n ≥ 1`.
- `price_change_kurtosis_strictMono`, `price_change_kurtosis_tendsto_three`:
  Strict monotonicity in `n`, `n = 1 ↦ 1`, and `Kurt(Δp_i) → 3` as `n → ∞`.
- `standardized_price_change_tendsto_gaussian`:
  Pointwise convergence of the standardized density
  `√(ybar / n) * f_n(z * √(ybar / n))` to the standard normal density
  `(1 / √(2 * π)) * exp (-z^2 / 2)` as `n → ∞`.
-/

noncomputable section

open scoped Real Topology NNReal ENNReal Interval
open Filter Set MeasureTheory

namespace AlvarezLippiMenuCost

section Proposition5

/-! ### Part 1: Wallis / Sine-Power Integrals and Beta-Gamma Normalization -/

/-- Wallis sine-power integral `S_m = ∫ θ in 0..π, sin θ ^ m`. -/
def sinPowIntegral (m : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, Real.sin θ ^ m

lemma sinPowIntegral_zero : sinPowIntegral 0 = π := by
  simp [sinPowIntegral]

lemma sinPowIntegral_one : sinPowIntegral 1 = 2 := by
  simp [sinPowIntegral, integral_sin]
  norm_num

lemma sinPowIntegral_add_two (m : ℕ) :
    sinPowIntegral (m + 2) = (((m : ℝ) + 1) / ((m : ℝ) + 2)) * sinPowIntegral m := by
  unfold sinPowIntegral
  rw [integral_sin_pow]
  simp only [Real.sin_zero, Real.sin_pi, zero_pow (Nat.succ_ne_zero m), zero_mul, sub_zero,
    zero_div, zero_add]

lemma sinPowIntegral_pos : ∀ m : ℕ, 0 < sinPowIntegral m
  | 0 => by rw [sinPowIntegral_zero]; exact Real.pi_pos
  | 1 => by rw [sinPowIntegral_one]; norm_num
  | m + 2 => by
      rw [sinPowIntegral_add_two m]
      have ih := sinPowIntegral_pos m
      positivity

lemma sinPowIntegral_antitone : Antitone sinPowIntegral := by
  refine antitone_nat_of_succ_le fun m => ?_
  unfold sinPowIntegral
  refine intervalIntegral.integral_mono_on Real.pi_pos.le ?_ ?_ fun θ hθ => ?_
  · exact (Real.continuous_sin.pow (m + 1)).intervalIntegrable 0 π
  · exact (Real.continuous_sin.pow m).intervalIntegrable 0 π
  · have hnonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
    have hle1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hnonneg m) hle1

lemma sinPowIntegral_mul_succ : ∀ m : ℕ,
    ((m : ℝ) + 1) * sinPowIntegral m * sinPowIntegral (m + 1) = 2 * π
  | 0 => by
      rw [sinPowIntegral_zero, sinPowIntegral_one]
      ring
  | m + 1 => by
      have ih := sinPowIntegral_mul_succ m
      rw [sinPowIntegral_add_two m]
      have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
      push_cast
      calc
        (((m : ℝ) + 1 + 1) * sinPowIntegral (m + 1)) *
            ((((m : ℝ) + 1) / ((m : ℝ) + 2)) * sinPowIntegral m)
            = (((m : ℝ) + 2) / ((m : ℝ) + 2)) *
                (((m : ℝ) + 1) * sinPowIntegral m * sinPowIntegral (m + 1)) := by ring
        _ = 1 * (2 * π) := by rw [div_self hm2, ih]
        _ = 2 * π := one_mul _

/-- Closed-form Gamma representation: `∫ θ in 0..π, sin θ ^ m = √π * Γ((m + 1)/2) / Γ((m + 2)/2)`. -/
lemma sinPowIntegral_eq_Gamma_div : ∀ m : ℕ,
    sinPowIntegral m = Real.sqrt π * Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 2) / 2)
  | 0 => by
      rw [sinPowIntegral_zero]
      norm_num [Real.Gamma_one_half_eq, Real.Gamma_one]
      exact (Real.mul_self_sqrt Real.pi_pos.le).symm
  | 1 => by
      rw [sinPowIntegral_one]
      have h32 : Real.Gamma (((1 : ℝ) + 2) / 2) = (1 / 2 : ℝ) * Real.sqrt π := by
        rw [show ((1 : ℝ) + 2) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
          Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      simp only [Nat.cast_one]
      rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one, h32]
      have hsq_ne : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp
  | m + 2 => by
      have ih := sinPowIntegral_eq_Gamma_div m
      rw [sinPowIntegral_add_two m, ih]
      have hm1 : (((m : ℝ) + 1) / 2) ≠ 0 := by positivity
      have hm2 : (((m : ℝ) + 2) / 2) ≠ 0 := by positivity
      have hg1 : Real.Gamma (((((m + 2 : ℕ) : ℝ) + 1) / 2)) =
          (((m : ℝ) + 1) / 2) * Real.Gamma (((m : ℝ) + 1) / 2) := by
        rw [show ((((m + 2 : ℕ) : ℝ) + 1) / 2) = (((m : ℝ) + 1) / 2) + 1 by push_cast; ring]
        exact Real.Gamma_add_one hm1
      have hg2 : Real.Gamma (((((m + 2 : ℕ) : ℝ) + 2) / 2)) =
          (((m : ℝ) + 2) / 2) * Real.Gamma (((m : ℝ) + 2) / 2) := by
        rw [show ((((m + 2 : ℕ) : ℝ) + 2) / 2) = (((m : ℝ) + 2) / 2) + 1 by push_cast; ring]
        exact Real.Gamma_add_one hm2
      rw [hg1, hg2]
      have hgm1 : Real.Gamma (((m : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hgm2 : Real.Gamma (((m : ℝ) + 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp

/-- Beta-integral representation of the normalizing denominator for `n ≥ 2`:
`sinPowIntegral (n - 2) = Re (B(1/2, (n - 1)/2))`. -/
lemma sinPowIntegral_eq_betaIntegral {n : ℕ} (hn : 2 ≤ n) :
    sinPowIntegral (n - 2) =
      (Complex.betaIntegral (1 / 2 : ℂ) (((n : ℝ) - 1) / 2 : ℂ)).re := by
  let v : ℝ := ((n : ℝ) - 1) / 2
  have hv_pos : 0 < v := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [v]
    linarith
  have hu : (0 : ℝ) < ((1 / 2 : ℝ) : ℂ).re := by norm_num
  have hv : (0 : ℝ) < (v : ℂ).re := by simpa [Complex.ofReal_re] using hv_pos
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div ((1 / 2 : ℝ) : ℂ) (v : ℂ) hu hv
  have hsum : ((1 / 2 : ℝ) : ℂ) + (v : ℂ) = (((1 / 2 + v : ℝ)) : ℂ) := by push_cast; rfl
  have harg : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hvarg : (((n : ℝ) - 1) / 2 : ℂ) = (v : ℂ) := by
    dsimp only [v]
    push_cast
    ring
  rw [harg, hvarg, hbeta, hsum, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re, Real.Gamma_one_half_eq,
    sinPowIntegral_eq_Gamma_div (n - 2), Nat.cast_sub hn]
  push_cast
  dsimp only [v]
  refine congrArg₂ (· / ·) (congrArg (Real.sqrt π * ·) (congrArg Real.Gamma ?_))
    (congrArg Real.Gamma ?_) <;> ring

lemma tendsto_natCast_mul_sinPowIntegral_sq :
    Tendsto (fun m : ℕ => (m : ℝ) * (sinPowIntegral m) ^ 2) atTop (𝓝 (2 * π)) := by
  have hlow : ∀ᶠ m : ℕ in atTop,
      ((m : ℝ) / ((m : ℝ) + 1)) * (2 * π) ≤ (m : ℝ) * (sinPowIntegral m) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with m _
    have hmono : sinPowIntegral (m + 1) ≤ sinPowIntegral m :=
      sinPowIntegral_antitone (Nat.le_succ m)
    have hmul : (m : ℝ) * sinPowIntegral m * sinPowIntegral (m + 1) ≤
        (m : ℝ) * (sinPowIntegral m) ^ 2 := by
      have hpos : 0 ≤ (m : ℝ) * sinPowIntegral m :=
        mul_nonneg (Nat.cast_nonneg m) (sinPowIntegral_pos m).le
      simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_left hmono hpos
    have hsucc := sinPowIntegral_mul_succ m
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have heq : (m : ℝ) * sinPowIntegral m * sinPowIntegral (m + 1) =
        ((m : ℝ) / ((m : ℝ) + 1)) * (((m : ℝ) + 1) * sinPowIntegral m * sinPowIntegral (m + 1)) := by
      field_simp
    rwa [heq, hsucc] at hmul
  have hupp : ∀ᶠ m : ℕ in atTop,
      (m : ℝ) * (sinPowIntegral m) ^ 2 ≤ 2 * π := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hmono : sinPowIntegral (k + 1) ≤ sinPowIntegral k :=
      sinPowIntegral_antitone (Nat.le_succ k)
    have hmul : ((k + 1 : ℕ) : ℝ) * (sinPowIntegral (k + 1)) ^ 2 ≤
        ((k : ℝ) + 1) * sinPowIntegral k * sinPowIntegral (k + 1) := by
      have hpos : 0 ≤ ((k : ℝ) + 1) * sinPowIntegral (k + 1) :=
        mul_nonneg (by positivity) (sinPowIntegral_pos (k + 1)).le
      have hle := mul_le_mul_of_nonneg_left hmono hpos
      push_cast
      linarith [show ((k : ℝ) + 1) * sinPowIntegral (k + 1) * sinPowIntegral (k + 1) =
        ((k : ℝ) + 1) * (sinPowIntegral (k + 1)) ^ 2 by ring,
        show ((k : ℝ) + 1) * sinPowIntegral (k + 1) * sinPowIntegral k =
        ((k : ℝ) + 1) * sinPowIntegral k * sinPowIntegral (k + 1) by ring]
    simpa [sinPowIntegral_mul_succ k] using hmul
  have hlim_low : Tendsto (fun m : ℕ => ((m : ℝ) / ((m : ℝ) + 1)) * (2 * π)) atTop (𝓝 (2 * π)) := by
    have hratio : Tendsto (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
      have heq : ∀ᶠ m : ℕ in atTop, (m : ℝ) / ((m : ℝ) + 1) = 1 - 1 / ((m : ℝ) + 1) := by
        filter_upwards with m
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
      have hdiv : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
    simpa using hratio.mul_const (2 * π)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds hlow hupp

/-! ### Part 2: Marginal Price-Change Density, Probability Measure & Exact Moments -/

/-- Normalizing constant `c_n(ybar) = 1 / (√ybar * S_{n-2})` for `n ≥ 2`. -/
def priceChangeNormConst (n : ℕ) (ybar : ℝ) : ℝ :=
  (Real.sqrt ybar * sinPowIntegral (n - 2))⁻¹

/-- Marginal density `f_n(x)` of a single product's price change `Δp_i` conditional on
`‖Δp‖^2 = ybar` (`n ≥ 2`), supported on `[-√ybar, √ybar]`. -/
def priceChangeDensity (n : ℕ) (ybar x : ℝ) : ℝ :=
  priceChangeNormConst n ybar * (1 - x ^ 2 / ybar) ^ (((n : ℝ) - 3) / 2)

/-- Nonnegative measurable density cutoff on `(-√ybar, √ybar]` for `n ≥ 2`. -/
def priceChangeDensityNNReal (n : ℕ) (ybar x : ℝ) : ℝ≥0 :=
  Real.toNNReal
    (if x ∈ Ioc (-Real.sqrt ybar) (Real.sqrt ybar) then priceChangeDensity n ybar x else 0)

/-- Probability distribution `priceChangeMeasure n ybar` of a single product's price change `Δp_i`
conditional on adjustment (`‖Δp‖^2 = ybar`) for every `n ≥ 1`:
- `n = 1`: symmetric Bernoulli `±√ybar`;
- `n ≥ 2`: Beta projection density `priceChangeDensity n ybar` on `[-√ybar, √ybar]`. -/
def priceChangeMeasure (n : ℕ) (ybar : ℝ) : Measure ℝ :=
  if n = 1 then
    (1 / 2 : ℝ≥0∞) • Measure.dirac (Real.sqrt ybar) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-Real.sqrt ybar)
  else
    volume.withDensity (fun x : ℝ => (priceChangeDensityNNReal n ybar x : ℝ≥0∞))

/-- Squared-price-change kurtosis `(E[(Δp_i)^4]) / (E[(Δp_i)^2])^2`. -/
def priceChangeKurtosis (n : ℕ) (ybar : ℝ) : ℝ :=
  (∫ x : ℝ, x ^ 4 ∂priceChangeMeasure n ybar) / (∫ x : ℝ, x ^ 2 ∂priceChangeMeasure n ybar) ^ 2

lemma priceChangeDensity_nonneg (n : ℕ) {ybar x : ℝ} (hybar : 0 < ybar)
    (hx : x ∈ Icc (-Real.sqrt ybar) (Real.sqrt ybar)) :
    0 ≤ priceChangeDensity n ybar x := by
  unfold priceChangeDensity priceChangeNormConst
  have hsqrt_pos : 0 < Real.sqrt ybar := Real.sqrt_pos.mpr hybar
  have hc_pos : 0 < (Real.sqrt ybar * sinPowIntegral (n - 2))⁻¹ :=
    inv_pos.mpr (mul_pos hsqrt_pos (sinPowIntegral_pos (n - 2)))
  have hx_sq : x ^ 2 ≤ ybar := by
    have h2 : x ^ 2 ≤ (Real.sqrt ybar) ^ 2 := by
      simpa using sq_le_sq' hx.1 hx.2
    simpa [Real.sq_sqrt hybar.le] using h2
  have hbase : 0 ≤ 1 - x ^ 2 / ybar := sub_nonneg.mpr ((div_le_one hybar).mpr hx_sq)
  exact mul_nonneg hc_pos.le (Real.rpow_nonneg hbase _)

lemma measurable_priceChangeDensityNNReal (n : ℕ) (ybar : ℝ) :
    Measurable (priceChangeDensityNNReal n ybar) := by
  unfold priceChangeDensityNNReal priceChangeDensity
  have hmeas_dens : Measurable (fun x : ℝ =>
      priceChangeNormConst n ybar * (1 - x ^ 2 / ybar) ^ (((n : ℝ) - 3) / 2)) := by
    refine measurable_const.mul ?_
    refine ((measurable_const.sub ((measurable_id.pow_const 2).div_const ybar))).pow_const _
  exact (Measurable.ite measurableSet_Ioc hmeas_dens measurable_const).real_toNNReal

lemma integral_priceChangeMeasure (n : ℕ) (hn : 1 ≤ n) {ybar : ℝ} (hybar : 0 < ybar)
    (g : ℝ → ℝ) :
    ∫ x : ℝ, g x ∂priceChangeMeasure n ybar =
      if n = 1 then (g (Real.sqrt ybar) + g (-Real.sqrt ybar)) / 2
      else ∫ x in (-Real.sqrt ybar)..(Real.sqrt ybar), g x * priceChangeDensity n ybar x := by
  unfold priceChangeMeasure
  by_cases h1 : n = 1
  · subst h1
    simp only [↓reduceIte]
    have h_int : ∀ a : ℝ, Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := fun a =>
      ((integrable_const (g a)).congr (ae_eq_dirac g).symm).smul_measure (by norm_num)
    rw [integral_add_measure (h_int _) (h_int _), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
    have hhalf : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    rw [hhalf]
    ring
  · simp only [h1, ↓reduceIte]
    rw [integral_withDensity_eq_integral_smul (measurable_priceChangeDensityNNReal n ybar)]
    have hfun : (fun x : ℝ => priceChangeDensityNNReal n ybar x • g x) =
        (Ioc (-Real.sqrt ybar) (Real.sqrt ybar)).indicator
          (fun x : ℝ => g x * priceChangeDensity n ybar x) := by
      ext x
      by_cases hx : x ∈ Ioc (-Real.sqrt ybar) (Real.sqrt ybar)
      · have hnn : 0 ≤ priceChangeDensity n ybar x :=
          priceChangeDensity_nonneg n hybar ⟨hx.1.le, hx.2⟩
        simp only [priceChangeDensityNNReal, hx, ↓reduceIte, NNReal.smul_def, smul_eq_mul,
          Real.coe_toNNReal _ hnn, indicator_of_mem hx]
        ring
      · simp only [priceChangeDensityNNReal, hx, ↓reduceIte, Real.toNNReal_zero,
          zero_smul, indicator_of_notMem hx]
    rw [hfun, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.sqrt_pos.mpr hybar])]

/-! ### Part 3: Case `n = 2` Moment Computation via Arcsine Antiderivatives -/

lemma integral_arcsin_moment_zero :
    ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (-1 / 2 : ℝ) = π := by
  have hcont : ContinuousOn Real.arcsin (uIcc (-1 : ℝ) 1) := Real.continuous_arcsin.continuousOn
  have hderiv : ∀ u ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt Real.arcsin ((1 - u ^ 2) ^ (-1 / 2 : ℝ)) u := by
    intro u hu
    have hd := Real.hasDerivAt_arcsin hu.1.ne' hu.2.ne
    have hsub : 0 < 1 - u ^ 2 := by
      have : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
      linarith
    refine hd.congr_deriv ?_
    rw [div_eq_mul_inv, one_mul, Real.sqrt_eq_rpow, ← Real.rpow_neg hsub.le, ← neg_div]
  have hpos : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 ≤ (1 - u ^ 2) ^ (-1 / 2 : ℝ) := fun u hu =>
    Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _
  have hint : IntervalIntegrable (fun u : ℝ => (1 - u ^ 2) ^ (-1 / 2 : ℝ)) volume (-1) 1 := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont ?_ ?_
    · simpa [min_eq_left (by norm_num : (-1 : ℝ) ≤ 1), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
        using hderiv
    · simpa [min_eq_left (by norm_num : (-1 : ℝ) ≤ 1), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
        using hpos
  have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num : (-1 : ℝ) < 1)
    hderiv hint (tendsto_nhdsWithin_of_tendsto_nhds (Real.continuous_arcsin.tendsto _))
    (tendsto_nhdsWithin_of_tendsto_nhds (Real.continuous_arcsin.tendsto _))
  rw [hev, Real.arcsin_one, Real.arcsin_neg_one]
  ring

lemma integral_arcsin_moment_two :
    ∫ u in (-1 : ℝ)..1, u ^ 2 * (1 - u ^ 2) ^ (-1 / 2 : ℝ) = π / 2 := by
  let F : ℝ → ℝ := fun u => (Real.arcsin u - u * Real.sqrt (1 - u ^ 2)) / 2
  have hcont_fn : Continuous F :=
    (Real.continuous_arcsin.sub
      (continuous_id.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))))
      |>.div_const 2
  have hcont : ContinuousOn F (uIcc (-1 : ℝ) 1) := hcont_fn.continuousOn
  have hderiv : ∀ u ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt F (u ^ 2 * (1 - u ^ 2) ^ (-1 / 2 : ℝ)) u := by
    intro u hu
    have hsub : 0 < 1 - u ^ 2 := by
      have : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
      linarith
    have hsq_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr hsub
    have ha : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - u ^ 2)) u :=
      Real.hasDerivAt_arcsin hu.1.ne' hu.2.ne
    have hinner : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * u) u := by
      have hp := (hasDerivAt_pow 2 u).neg.const_add 1
      refine (hp.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [sub_eq_add_neg])).congr_deriv ?_
      ring
    have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
        ((-2 * u) / (2 * Real.sqrt (1 - u ^ 2))) u := hinner.sqrt hsub.ne'
    have hprod : HasDerivAt (fun t : ℝ => t * Real.sqrt (1 - t ^ 2))
        (1 * Real.sqrt (1 - u ^ 2) + u * ((-2 * u) / (2 * Real.sqrt (1 - u ^ 2)))) u :=
      (hasDerivAt_id u).mul hsqrt
    have hF := (ha.sub hprod).div_const 2
    refine (hF.congr_of_eventuallyEq (Eventually.of_forall fun t => by dsimp [F])).congr_deriv ?_
    have hrpow : (1 - u ^ 2) ^ (-1 / 2 : ℝ) = (Real.sqrt (1 - u ^ 2))⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hsub.le, ← Real.sqrt_eq_rpow]
    rw [hrpow]
    have hsq_ne : Real.sqrt (1 - u ^ 2) ≠ 0 := hsq_pos.ne'
    field_simp [hsq_ne]
    rw [Real.sq_sqrt hsub.le]
    ring
  have hpos : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 ≤ u ^ 2 * (1 - u ^ 2) ^ (-1 / 2 : ℝ) := fun u hu =>
    mul_nonneg (sq_nonneg u) (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _)
  have hint : IntervalIntegrable (fun u : ℝ => u ^ 2 * (1 - u ^ 2) ^ (-1 / 2 : ℝ)) volume (-1) 1 := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont ?_ ?_
    · simpa [min_eq_left (by norm_num : (-1 : ℝ) ≤ 1), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
        using hderiv
    · simpa [min_eq_left (by norm_num : (-1 : ℝ) ≤ 1), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
        using hpos
  have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num : (-1 : ℝ) < 1)
    hderiv hint (tendsto_nhdsWithin_of_tendsto_nhds hcont_fn.continuousAt.tendsto)
    (tendsto_nhdsWithin_of_tendsto_nhds hcont_fn.continuousAt.tendsto)
  have hev2 : F 1 - F (-1) = π / 2 := by
    dsimp only [F]
    norm_num [Real.arcsin_one, Real.arcsin_neg_one]
    ring
  rw [hev, hev2]

lemma integral_arcsin_moment_four :
    ∫ u in (-1 : ℝ)..1, u ^ 4 * (1 - u ^ 2) ^ (-1 / 2 : ℝ) = 3 * π / 8 := by
  let F : ℝ → ℝ := fun u =>
    (3 * Real.arcsin u - (3 * u + 2 * u ^ 3) * Real.sqrt (1 - u ^ 2)) / 8
  have hcont_fn : Continuous F :=
    ((continuous_const.mul Real.continuous_arcsin).sub
      (((continuous_const.mul continuous_id).add (continuous_const.mul (continuous_pow 3))).mul
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))))).div_const 8
  have hcont : ContinuousOn F (uIcc (-1 : ℝ) 1) := hcont_fn.continuousOn
  have hderiv : ∀ u ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt F (u ^ 4 * (1 - u ^ 2) ^ (-1 / 2 : ℝ)) u := by
    intro u hu
    have hsub : 0 < 1 - u ^ 2 := by
      have : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
      linarith
    have hsq_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr hsub
    have ha : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - u ^ 2)) u :=
      Real.hasDerivAt_arcsin hu.1.ne' hu.2.ne
    have hpoly : HasDerivAt (fun t : ℝ => 3 * t + 2 * t ^ 3) (3 + 6 * u ^ 2) u := by
      have hp1 := (hasDerivAt_id u).const_mul 3
      have hp2 := (hasDerivAt_pow 3 u).const_mul 2
      exact (hp1.add hp2).congr_deriv (by ring)
    have hinner : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * u) u := by
      have hp := (hasDerivAt_pow 2 u).neg.const_add 1
      refine (hp.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [sub_eq_add_neg])).congr_deriv ?_
      ring
    have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
        ((-2 * u) / (2 * Real.sqrt (1 - u ^ 2))) u := hinner.sqrt hsub.ne'
    have hprod := hpoly.mul hsqrt
    have hF := ((ha.const_mul 3).sub hprod).div_const 8
    refine (hF.congr_of_eventuallyEq (Eventually.of_forall fun t => by dsimp [F])).congr_deriv ?_
    have hrpow : (1 - u ^ 2) ^ (-1 / 2 : ℝ) = (Real.sqrt (1 - u ^ 2))⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hsub.le, ← Real.sqrt_eq_rpow]
    rw [hrpow]
    have hsq_ne : Real.sqrt (1 - u ^ 2) ≠ 0 := hsq_pos.ne'
    field_simp [hsq_ne]
    rw [Real.sq_sqrt hsub.le]
    ring
  have hpos : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 ≤ u ^ 4 * (1 - u ^ 2) ^ (-1 / 2 : ℝ) := fun u hu =>
    mul_nonneg (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _)
      (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _)
  have hint : IntervalIntegrable (fun u : ℝ => u ^ 4 * (1 - u ^ 2) ^ (-1 / 2 : ℝ)) volume (-1) 1 := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont ?_ ?_
    · simpa [min_eq_left (by norm_num : (-1 : ℝ) ≤ 1), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
        using hderiv
    · simpa [min_eq_left (by norm_num : (-1 : ℝ) ≤ 1), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
        using hpos
  have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num : (-1 : ℝ) < 1)
    hderiv hint (tendsto_nhdsWithin_of_tendsto_nhds (hcont_fn.continuousAt.tendsto))
    (tendsto_nhdsWithin_of_tendsto_nhds (hcont_fn.continuousAt.tendsto))
  have hev2 : F 1 - F (-1) = 3 * π / 8 := by
    dsimp only [F]
    norm_num [Real.arcsin_one, Real.arcsin_neg_one]
    ring
  rw [hev, hev2]

/-! ### Part 4: Trigonometric Substitution for All `n ≥ 3` -/

lemma intervalIntegral_pow_trig_reduction {n : ℕ} (hn3 : 3 ≤ n) {ybar : ℝ} (hybar : 0 < ybar)
    (k : ℕ) :
    ∫ x in (-Real.sqrt ybar)..(Real.sqrt ybar),
        x ^ k * (1 - x ^ 2 / ybar) ^ (((n : ℝ) - 3) / 2) =
      (Real.sqrt ybar) ^ (k + 1) *
        ∫ φ in (0 : ℝ)..π, (-Real.cos φ) ^ k * (Real.sin φ) ^ (n - 2) := by
  have hsqrt_pos : 0 < Real.sqrt ybar := Real.sqrt_pos.mpr hybar
  let f : ℝ → ℝ := fun θ => Real.sqrt ybar * Real.sin θ
  let f' : ℝ → ℝ := fun θ => Real.sqrt ybar * Real.cos θ
  let g : ℝ → ℝ := fun x => x ^ k * (1 - x ^ 2 / ybar) ^ (((n : ℝ) - 3) / 2)
  have hf : ∀ θ ∈ uIcc (-π / 2) (π / 2), HasDerivAt f (f' θ) θ := fun θ _ =>
    (Real.hasDerivAt_sin θ).const_mul (Real.sqrt ybar)
  have hf' : ContinuousOn f' (uIcc (-π / 2) (π / 2)) :=
    (continuous_const.mul Real.continuous_cos).continuousOn
  have hg : Continuous g := by
    refine (continuous_pow k).mul ?_
    exact (continuous_const.sub ((continuous_pow 2).div_const ybar)).rpow_const fun x => by
      right
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      linarith
  have hcomp := intervalIntegral.integral_comp_mul_deriv hf hf' hg
  have ha : f (-π / 2) = -Real.sqrt ybar := by
    dsimp only [f]
    rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
    ring
  have hb : f (π / 2) = Real.sqrt ybar := by
    dsimp only [f]
    rw [Real.sin_pi_div_two, mul_one]
  rw [ha, hb] at hcomp
  rw [← hcomp]
  have hcongr : EqOn (fun θ : ℝ => (g ∘ f) θ * f' θ)
      (fun θ : ℝ => (Real.sqrt ybar) ^ (k + 1) * (Real.sin θ ^ k * Real.cos θ ^ (n - 2)))
      [[(-π / 2 : ℝ), π / 2]] := by
    intro θ hθ
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hθ' : θ ∈ Icc (-(π / 2)) (π / 2) := by simpa [neg_div] using hθ
    have hcos_nonneg : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ'
    dsimp only [Function.comp_apply, g, f, f']
    have hsub_cos : 1 - (Real.sqrt ybar * Real.sin θ) ^ 2 / ybar = Real.cos θ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hybar.le]
      field_simp [hybar.ne']
      linarith [Real.sin_sq_add_cos_sq θ]
    have hrpow_cos : (Real.cos θ ^ 2) ^ (((n : ℝ) - 3) / 2) = Real.cos θ ^ (n - 3) := by
      rw [← Real.rpow_natCast (Real.cos θ) 2, ← Real.rpow_mul hcos_nonneg]
      have hexp : ((2 : ℕ) : ℝ) * (((n : ℝ) - 3) / 2) = ((n - 3 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hn3]
        push_cast
        ring
      rw [hexp, Real.rpow_natCast]
    rw [hsub_cos, hrpow_cos, mul_pow]
    have hpow_n2 : Real.cos θ ^ (n - 3) * Real.cos θ = Real.cos θ ^ (n - 2) := by
      rw [← pow_succ, show n - 3 + 1 = n - 2 by omega]
    calc
      (Real.sqrt ybar) ^ k * Real.sin θ ^ k * Real.cos θ ^ (n - 3) *
          (Real.sqrt ybar * Real.cos θ)
          = ((Real.sqrt ybar) ^ k * Real.sqrt ybar) *
              (Real.sin θ ^ k * (Real.cos θ ^ (n - 3) * Real.cos θ)) := by ring
      _ = (Real.sqrt ybar) ^ (k + 1) * (Real.sin θ ^ k * Real.cos θ ^ (n - 2)) := by
            rw [← pow_succ, hpow_n2]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  congr 1
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun θ : ℝ => Real.sin θ ^ k * Real.cos θ ^ (n - 2)) (a := (0 : ℝ)) (b := π) (π / 2)
  have h0 : (0 : ℝ) - π / 2 = -π / 2 := by ring
  have hpi : π - π / 2 = π / 2 := by ring
  rw [h0, hpi] at hshift
  rw [← hshift]
  refine intervalIntegral.integral_congr fun φ _ => ?_
  rw [Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]

/-! ### Part 5: Main Theorems (Proposition 5) -/

lemma integral_n2_moment {ybar : ℝ} (hybar : 0 < ybar) (k : ℕ) :
    ∫ x in (-Real.sqrt ybar)..(Real.sqrt ybar),
        x ^ k * (1 - x ^ 2 / ybar) ^ (-1 / 2 : ℝ) =
      (Real.sqrt ybar) ^ (k + 1) *
        ∫ u in (-1 : ℝ)..1, u ^ k * (1 - u ^ 2) ^ (-1 / 2 : ℝ) := by
  have hsqrt_pos : 0 < Real.sqrt ybar := Real.sqrt_pos.mpr hybar
  have hsqrt_ne : Real.sqrt ybar ≠ 0 := hsqrt_pos.ne'
  let f : ℝ → ℝ := fun u => (Real.sqrt ybar) ^ k * (u ^ k * (1 - u ^ 2) ^ (-1 / 2 : ℝ))
  have hcongr : EqOn
      (fun x : ℝ => x ^ k * (1 - x ^ 2 / ybar) ^ (-1 / 2 : ℝ))
      (fun x : ℝ => f (x / Real.sqrt ybar))
      [[-Real.sqrt ybar, Real.sqrt ybar]] := by
    intro x _
    dsimp only [f]
    have hdiv : (x / Real.sqrt ybar) ^ 2 = x ^ 2 / ybar := by
      rw [div_pow, Real.sq_sqrt hybar.le]
    rw [hdiv, div_pow, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero k hsqrt_ne)]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_comp_div f hsqrt_ne]
  have ha : -Real.sqrt ybar / Real.sqrt ybar = -1 := by field_simp
  have hb : Real.sqrt ybar / Real.sqrt ybar = 1 := by field_simp
  rw [ha, hb, smul_eq_mul]
  dsimp only [f]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- **Proposition 5(a)**: For every `n ≥ 1` and `ybar > 0`, the marginal price-change
distribution has total mass `1` (and `f_n` integrates to `1` on `[-√ybar, √ybar]` for `n ≥ 2`). -/
theorem price_change_density_integrates_one (n : ℕ) (hn : 1 ≤ n) {ybar : ℝ} (hybar : 0 < ybar) :
    ∫ _x : ℝ, (1 : ℝ) ∂priceChangeMeasure n ybar = 1 ∧
      (2 ≤ n → ∫ x in (-Real.sqrt ybar)..(Real.sqrt ybar), priceChangeDensity n ybar x = 1) := by
  have hsqrt_pos : 0 < Real.sqrt ybar := Real.sqrt_pos.mpr hybar
  have hev_mass : ∫ _x : ℝ, (1 : ℝ) ∂priceChangeMeasure n ybar = 1 := by
    rw [integral_priceChangeMeasure n hn hybar]
    by_cases h1 : n = 1
    · subst h1
      norm_num
    · simp only [h1, ↓reduceIte, one_mul]
      have hn2 : 2 ≤ n := by omega
      unfold priceChangeDensity priceChangeNormConst
      rw [intervalIntegral.integral_const_mul]
      by_cases h2 : n = 2
      · subst h2
        rw [sinPowIntegral_zero, show (((2 : ℕ) : ℝ) - 3) / 2 = -1 / 2 by norm_num]
        have h0 := integral_n2_moment hybar 0
        simp only [pow_zero, one_mul, zero_add, pow_one] at h0
        rw [h0, integral_arcsin_moment_zero]
        have hsq_ne : Real.sqrt ybar ≠ 0 := hsqrt_pos.ne'
        field_simp [hsq_ne, Real.pi_pos.ne']
      · have hn3 : 3 ≤ n := by omega
        have hred := intervalIntegral_pow_trig_reduction hn3 hybar 0
        simp only [pow_zero, one_mul, zero_add, pow_one] at hred
        have hred' : ∫ x in (-Real.sqrt ybar)..(Real.sqrt ybar),
            (1 - x ^ 2 / ybar) ^ (((n : ℝ) - 3) / 2) =
            Real.sqrt ybar * sinPowIntegral (n - 2) := by
          simpa [sinPowIntegral] using hred
        rw [hred']
        have hsq_ne : Real.sqrt ybar ≠ 0 := hsqrt_pos.ne'
        have hs_ne : sinPowIntegral (n - 2) ≠ 0 := (sinPowIntegral_pos (n - 2)).ne'
        field_simp [hsq_ne, hs_ne]
  refine ⟨hev_mass, fun hn2 => ?_⟩
  have h1 : n ≠ 1 := by omega
  have hmem := hev_mass
  rw [integral_priceChangeMeasure n hn hybar] at hmem
  simp only [h1, ↓reduceIte, one_mul] at hmem
  exact hmem

/-- **Proposition 5(b)**: For every `n ≥ 1` and `ybar > 0`, the second moment of a single
product's price change conditional on adjustment is `E[(Δp_i)^2] = ybar / n`. -/
theorem price_change_second_moment (n : ℕ) (hn : 1 ≤ n) {ybar : ℝ} (hybar : 0 < ybar) :
    ∫ x : ℝ, x ^ 2 ∂priceChangeMeasure n ybar = ybar / (n : ℝ) ∧
      (2 ≤ n → ∫ x in (-Real.sqrt ybar)..(Real.sqrt ybar),
        x ^ 2 * priceChangeDensity n ybar x = ybar / (n : ℝ)) := by
  have hsqrt_pos : 0 < Real.sqrt ybar := Real.sqrt_pos.mpr hybar
  have hev_m2 : ∫ x : ℝ, x ^ 2 ∂priceChangeMeasure n ybar = ybar / (n : ℝ) := by
    rw [integral_priceChangeMeasure n hn hybar]
    by_cases h1 : n = 1
    · subst h1
      simp only [↓reduceIte, even_two, Even.neg_pow, Real.sq_sqrt hybar.le, Nat.cast_one, div_one]
      ring
    · simp only [h1, ↓reduceIte]
      have hn2 : 2 ≤ n := by omega
      unfold priceChangeDensity priceChangeNormConst
      have hpull : ∫ x in (-Real.sqrt ybar)..(Real.sqrt ybar),
          x ^ 2 * ((Real.sqrt ybar * sinPowIntegral (n - 2))⁻¹ *
            (1 - x ^ 2 / ybar) ^ (((n : ℝ) - 3) / 2)) =
          (Real.sqrt ybar * sinPowIntegral (n - 2))⁻¹ *
            ∫ x in (-Real.sqrt ybar)..(Real.sqrt ybar),
              x ^ 2 * (1 - x ^ 2 / ybar) ^ (((n : ℝ) - 3) / 2) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ => by ring
      rw [hpull]
      by_cases h2 : n = 2
      · subst h2
        rw [sinPowIntegral_zero, show (((2 : ℕ) : ℝ) - 3) / 2 = -1 / 2 by norm_num]
        rw [integral_n2_moment hybar 2, integral_arcsin_moment_two]
        have hcube : (Real.sqrt ybar) ^ (2 + 1) = Real.sqrt ybar * ybar := by
          rw [pow_succ', Real.sq_sqrt hybar.le]
        rw [hcube]
        have hsq_ne : Real.sqrt ybar ≠ 0 := hsqrt_pos.ne'
        push_cast
        field_simp [hsq_ne, Real.pi_pos.ne']
      · have hn3 : 3 ≤ n := by omega
        have hred := intervalIntegral_pow_trig_reduction hn3 hybar 2
        have hcos2 : (∫ φ in (0 : ℝ)..π, (-Real.cos φ) ^ 2 * Real.sin φ ^ (n - 2)) =
            sinPowIntegral (n - 2) - sinPowIntegral n := by
          have hint1 : IntervalIntegrable (fun φ : ℝ => Real.sin φ ^ (n - 2)) volume 0 π :=
            (Real.continuous_sin.pow _).intervalIntegrable 0 π
          have hint2 : IntervalIntegrable (fun φ : ℝ => Real.sin φ ^ n) volume 0 π :=
            (Real.continuous_sin.pow _).intervalIntegrable 0 π
          have heq : EqOn (fun φ : ℝ => (-Real.cos φ) ^ 2 * Real.sin φ ^ (n - 2))
              (fun φ : ℝ => Real.sin φ ^ (n - 2) - Real.sin φ ^ n) [[(0 : ℝ), π]] := by
            intro φ _
            dsimp only
            rw [neg_sq]
            have hsc : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by
              linarith [Real.sin_sq_add_cos_sq φ]
            rw [hsc, sub_mul, one_mul, ← pow_add, show 2 + (n - 2) = n by omega]
          rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_sub hint1 hint2]
          rfl
        have hsin_rec : sinPowIntegral n = (((n : ℝ) - 1) / (n : ℝ)) * sinPowIntegral (n - 2) := by
          have heq_n : n = (n - 2) + 2 := by omega
          conv_lhs => rw [heq_n]
          rw [sinPowIntegral_add_two (n - 2), Nat.cast_sub (by omega : 2 ≤ n)]
          push_cast
          congr 2 <;> ring
        have hcube : (Real.sqrt ybar) ^ (2 + 1) = Real.sqrt ybar * ybar := by
          rw [pow_succ', Real.sq_sqrt hybar.le]
        rw [hred, hcos2, hsin_rec, hcube]
        have hsq_ne : Real.sqrt ybar ≠ 0 := hsqrt_pos.ne'
        have hs_ne : sinPowIntegral (n - 2) ≠ 0 := (sinPowIntegral_pos (n - 2)).ne'
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        field_simp [hsq_ne, hs_ne, hn_ne]
        ring
  refine ⟨hev_m2, fun hn2 => ?_⟩
  have h1 : n ≠ 1 := by omega
  have hmem := hev_m2
  rw [integral_priceChangeMeasure n hn hybar] at hmem
  simp only [h1, ↓reduceIte] at hmem
  exact hmem

/-- **Proposition 5(c)**: For every `n ≥ 1` and `ybar > 0`, the fourth moment of a single
product's price change conditional on adjustment is `E[(Δp_i)^4] = (3 * ybar^2) / (n * (n + 2))`. -/
theorem price_change_fourth_moment (n : ℕ) (hn : 1 ≤ n) {ybar : ℝ} (hybar : 0 < ybar) :
    ∫ x : ℝ, x ^ 4 ∂priceChangeMeasure n ybar =
        3 * ybar ^ 2 / ((n : ℝ) * ((n : ℝ) + 2)) ∧
      (2 ≤ n → ∫ x in (-Real.sqrt ybar)..(Real.sqrt ybar),
        x ^ 4 * priceChangeDensity n ybar x = 3 * ybar ^ 2 / ((n : ℝ) * ((n : ℝ) + 2))) := by
  have hsqrt_pos : 0 < Real.sqrt ybar := Real.sqrt_pos.mpr hybar
  have hev_m4 : ∫ x : ℝ, x ^ 4 ∂priceChangeMeasure n ybar =
      3 * ybar ^ 2 / ((n : ℝ) * ((n : ℝ) + 2)) := by
    rw [integral_priceChangeMeasure n hn hybar]
    by_cases h1 : n = 1
    · subst h1
      simp only [↓reduceIte, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, neg_sq,
        Real.sq_sqrt hybar.le, Nat.cast_one]
      norm_num
    · simp only [h1, ↓reduceIte]
      have hn2 : 2 ≤ n := by omega
      unfold priceChangeDensity priceChangeNormConst
      have hpull : ∫ x in (-Real.sqrt ybar)..(Real.sqrt ybar),
          x ^ 4 * ((Real.sqrt ybar * sinPowIntegral (n - 2))⁻¹ *
            (1 - x ^ 2 / ybar) ^ (((n : ℝ) - 3) / 2)) =
          (Real.sqrt ybar * sinPowIntegral (n - 2))⁻¹ *
            ∫ x in (-Real.sqrt ybar)..(Real.sqrt ybar),
              x ^ 4 * (1 - x ^ 2 / ybar) ^ (((n : ℝ) - 3) / 2) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ => by ring
      rw [hpull]
      by_cases h2 : n = 2
      · subst h2
        rw [sinPowIntegral_zero, show (((2 : ℕ) : ℝ) - 3) / 2 = -1 / 2 by norm_num]
        rw [integral_n2_moment hybar 4, integral_arcsin_moment_four]
        have hfifth : (Real.sqrt ybar) ^ (4 + 1) = Real.sqrt ybar * ybar ^ 2 := by
          rw [pow_succ', show (Real.sqrt ybar) ^ 4 = ((Real.sqrt ybar) ^ 2) ^ 2 by ring,
            Real.sq_sqrt hybar.le]
        rw [hfifth]
        have hsq_ne : Real.sqrt ybar ≠ 0 := hsqrt_pos.ne'
        push_cast
        field_simp [hsq_ne, Real.pi_pos.ne']
        ring
      · have hn3 : 3 ≤ n := by omega
        have hred := intervalIntegral_pow_trig_reduction hn3 hybar 4
        have hcos4 : (∫ φ in (0 : ℝ)..π, (-Real.cos φ) ^ 4 * Real.sin φ ^ (n - 2)) =
            sinPowIntegral (n - 2) - 2 * sinPowIntegral n + sinPowIntegral (n + 2) := by
          have hint1 : IntervalIntegrable (fun φ : ℝ => Real.sin φ ^ (n - 2)) volume 0 π :=
            (Real.continuous_sin.pow _).intervalIntegrable 0 π
          have hint2 : IntervalIntegrable (fun φ : ℝ => 2 * Real.sin φ ^ n) volume 0 π :=
            ((Real.continuous_sin.pow _).const_mul 2).intervalIntegrable 0 π
          have hint3 : IntervalIntegrable (fun φ : ℝ => Real.sin φ ^ (n + 2)) volume 0 π :=
            (Real.continuous_sin.pow _).intervalIntegrable 0 π
          have heq : EqOn (fun φ : ℝ => (-Real.cos φ) ^ 4 * Real.sin φ ^ (n - 2))
              (fun φ : ℝ => Real.sin φ ^ (n - 2) - 2 * Real.sin φ ^ n + Real.sin φ ^ (n + 2))
              [[(0 : ℝ), π]] := by
            intro φ _
            dsimp only
            have hneg4 : (-Real.cos φ) ^ 4 = (Real.cos φ ^ 2) ^ 2 := by ring
            have hsc : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by
              linarith [Real.sin_sq_add_cos_sq φ]
            rw [hneg4, hsc]
            have hpow_n : Real.sin φ ^ 2 * Real.sin φ ^ (n - 2) = Real.sin φ ^ n := by
              rw [← pow_add, show 2 + (n - 2) = n by omega]
            have hpow_n2 : Real.sin φ ^ 4 * Real.sin φ ^ (n - 2) = Real.sin φ ^ (n + 2) := by
              rw [← pow_add, show 4 + (n - 2) = n + 2 by omega]
            calc
              (1 - Real.sin φ ^ 2) ^ 2 * Real.sin φ ^ (n - 2)
                  = Real.sin φ ^ (n - 2) - 2 * (Real.sin φ ^ 2 * Real.sin φ ^ (n - 2)) +
                      Real.sin φ ^ 4 * Real.sin φ ^ (n - 2) := by ring
              _ = Real.sin φ ^ (n - 2) - 2 * Real.sin φ ^ n + Real.sin φ ^ (n + 2) := by
                    rw [hpow_n, hpow_n2]
          rw [intervalIntegral.integral_congr heq,
            intervalIntegral.integral_add (hint1.sub hint2) hint3,
            intervalIntegral.integral_sub hint1 hint2,
            intervalIntegral.integral_const_mul]
          rfl
        have hsin_n : sinPowIntegral n = (((n : ℝ) - 1) / (n : ℝ)) * sinPowIntegral (n - 2) := by
          have heq_n : n = (n - 2) + 2 := by omega
          conv_lhs => rw [heq_n]
          rw [sinPowIntegral_add_two (n - 2), Nat.cast_sub (by omega : 2 ≤ n)]
          push_cast
          congr 2 <;> ring
        have hsin_n2 : sinPowIntegral (n + 2) =
            (((n : ℝ) + 1) / ((n : ℝ) + 2)) * sinPowIntegral n := sinPowIntegral_add_two n
        have hfifth : (Real.sqrt ybar) ^ (4 + 1) = Real.sqrt ybar * ybar ^ 2 := by
          rw [pow_succ', show (Real.sqrt ybar) ^ 4 = ((Real.sqrt ybar) ^ 2) ^ 2 by ring,
            Real.sq_sqrt hybar.le]
        rw [hred, hcos4, hsin_n2, hsin_n, hfifth]
        have hsq_ne : Real.sqrt ybar ≠ 0 := hsqrt_pos.ne'
        have hs_ne : sinPowIntegral (n - 2) ≠ 0 := (sinPowIntegral_pos (n - 2)).ne'
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hsq_ne, hs_ne, hn_ne, hn2_ne]
        ring
  refine ⟨hev_m4, fun hn2 => ?_⟩
  have h1 : n ≠ 1 := by omega
  have hmem := hev_m4
  rw [integral_priceChangeMeasure n hn hybar] at hmem
  simp only [h1, ↓reduceIte] at hmem
  exact hmem

/-- **Proposition 5(d)**: **Alvarez–Lippi Kurtosis Formula**: for every `n ≥ 1` and `ybar > 0`,
`Kurt(Δp_i) = (3 * n) / (n + 2)`. -/
theorem price_change_kurtosis (n : ℕ) (hn : 1 ≤ n) {ybar : ℝ} (hybar : 0 < ybar) :
    priceChangeKurtosis n ybar = 3 * (n : ℝ) / ((n : ℝ) + 2) := by
  unfold priceChangeKurtosis
  rw [(price_change_second_moment n hn hybar).1, (price_change_fourth_moment n hn hybar).1]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
  have hy_ne : ybar ≠ 0 := hybar.ne'
  field_simp [hn_ne, hn2_ne, hy_ne]

/-- **Proposition 5(e)**: Kurtosis `n ↦ 3 * n / (n + 2)` is strictly increasing in `n`,
equals `1` at the Golosov–Lucas single-product boundary (`n = 1`), and is strictly less than `3`. -/
theorem price_change_kurtosis_strictMono :
    StrictMono (fun n : ℕ => 3 * (n : ℝ) / ((n : ℝ) + 2)) ∧
      (3 * (1 : ℝ) / ((1 : ℝ) + 2) = 1) ∧
      (∀ n : ℕ, 3 * (n : ℝ) / ((n : ℝ) + 2) < 3) := by
  refine ⟨?_, by norm_num, ?_⟩
  · refine strictMono_nat_of_lt_succ fun n => ?_
    have h1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 2 := by positivity
    rw [div_lt_div_iff₀ h1 h2]
    push_cast
    linarith
  · intro n
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    linarith

/-- **Proposition 5(f)**: As the number of products `n → ∞`, `Kurt(Δp_i) → 3` (Gaussian kurtosis). -/
theorem price_change_kurtosis_tendsto_three :
    Tendsto (fun n : ℕ => 3 * (n : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 3) := by
  have heq : (fun n : ℕ => 3 * (n : ℝ) / ((n : ℝ) + 2)) =
      fun n : ℕ => 3 - 6 / ((n : ℝ) + 2) := by
    ext n
    have hpos : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [heq]
  have hdiv : Tendsto (fun n : ℕ => (6 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  simpa using (tendsto_const_nhds (x := (3 : ℝ))).sub hdiv

/-- **Proposition 5(g)** (Gaussian Limit as `n → ∞`): For every `ybar > 0` and every `z : ℝ`,
the standardized marginal price-change density `√(ybar / n) * f_n(z * √(ybar / n))`
converges pointwise to `(1 / √(2 * π)) * exp (-z^2 / 2)`. -/
theorem standardized_price_change_tendsto_gaussian {ybar : ℝ} (hybar : 0 < ybar) (z : ℝ) :
    Tendsto
      (fun n : ℕ =>
        Real.sqrt (ybar / (n : ℝ)) * priceChangeDensity n ybar (z * Real.sqrt (ybar / (n : ℝ))))
      atTop (𝓝 ((1 / Real.sqrt (2 * π)) * Real.exp (-(z ^ 2) / 2))) := by
  -- Step 1: Normalization factor `1 / (√n * S_{n-2}) → 1 / √(2 * π)`.
  have hS_lim :
      Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ) * sinPowIntegral (n - 2))⁻¹)
        atTop (𝓝 (1 / Real.sqrt (2 * π))) := by
    have hshift : Tendsto (fun n : ℕ => ((n - 2 : ℕ) : ℝ) * (sinPowIntegral (n - 2)) ^ 2)
        atTop (𝓝 (2 * π)) := by
      have hsub : Tendsto (fun n : ℕ => n - 2) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨b + 2, fun n hn => by omega⟩
      exact tendsto_natCast_mul_sinPowIntegral_sq.comp hsub
    have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ((n - 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hev : ∀ᶠ n : ℕ in atTop,
          (n : ℝ) / ((n - 2 : ℕ) : ℝ) = 1 + 2 / ((n : ℝ) - 2) := by
        filter_upwards [eventually_ge_atTop 3] with n hn
        have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [Nat.cast_sub (by omega : 2 ≤ n)]
        push_cast
        have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
        field_simp
        ring
      refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
      have hdiv : Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) - 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
    have hprod_sq : Tendsto (fun n : ℕ => (n : ℝ) * (sinPowIntegral (n - 2)) ^ 2)
        atTop (𝓝 (2 * π)) := by
      have hev : ∀ᶠ n : ℕ in atTop,
          ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) *
              (((n - 2 : ℕ) : ℝ) * (sinPowIntegral (n - 2)) ^ 2) =
            (n : ℝ) * (sinPowIntegral (n - 2)) ^ 2 := by
        filter_upwards [eventually_ge_atTop 3] with n hn
        have hn2 : ((n - 2 : ℕ) : ℝ) ≠ 0 := by
          have : 0 < n - 2 := by omega
          exact Nat.cast_ne_zero.mpr this.ne'
        field_simp
      exact (hratio.mul hshift |>.congr' hev).trans (by simp)
    have hsqrt_lim : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * sinPowIntegral (n - 2))
        atTop (𝓝 (Real.sqrt (2 * π))) := by
      have heq : (fun n : ℕ => Real.sqrt ((n : ℝ) * (sinPowIntegral (n - 2)) ^ 2)) =
          (fun n : ℕ => Real.sqrt (n : ℝ) * sinPowIntegral (n - 2)) := by
        ext n
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (sinPowIntegral_pos _).le]
      rw [← heq]
      exact Real.continuous_sqrt.continuousAt.tendsto.comp hprod_sq
    have hne : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    simpa [one_div] using hsqrt_lim.inv₀ hne
  -- Step 2: Exponential factor `(1 - z^2 / n) ^ ((n - 3)/2) → exp (-z^2 / 2)`.
  have hexp_lim :
      Tendsto (fun n : ℕ => (1 - z ^ 2 / (n : ℝ)) ^ (((n : ℝ) - 3) / 2))
        atTop (𝓝 (Real.exp (-(z ^ 2) / 2))) := by
    have hlin : HasDerivAt (fun u : ℝ => 1 - z ^ 2 * u) (-(z ^ 2)) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_mul (-(z ^ 2))).const_add 1
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun u => by simp; ring)).congr_deriv ?_
      ring
    have hφ : HasDerivAt (fun u : ℝ => Real.log (1 - z ^ 2 * u)) (-(z ^ 2)) 0 :=
      (hlin.log (by norm_num)).congr_deriv (by simp)
    have hslope := hφ.tendsto_slope_zero_right
    have hinv_nat : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
    have hn_log : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 - z ^ 2 / (n : ℝ)))
        atTop (𝓝 (-(z ^ 2))) := by
      have hcomp := hslope.comp hinv_nat
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      simp [Function.comp_apply, zero_add, mul_zero, sub_zero, Real.log_one, inv_inv, div_eq_mul_inv]
    have hfrac : Tendsto (fun n : ℕ => ((n : ℝ) - 3) / (2 * (n : ℝ))) atTop (𝓝 (1 / 2 : ℝ)) := by
      have hev : ∀ᶠ n : ℕ in atTop,
          ((n : ℝ) - 3) / (2 * (n : ℝ)) = 1 / 2 - 3 / (2 * (n : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
      have hdiv : Tendsto (fun n : ℕ => (3 : ℝ) / (2 * (n : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop)
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hdiv
    have harg : Tendsto (fun n : ℕ => (((n : ℝ) - 3) / 2) * Real.log (1 - z ^ 2 / (n : ℝ)))
        atTop (𝓝 (-(z ^ 2) / 2)) := by
      have hprod := hfrac.mul hn_log
      have hev : ∀ᶠ n : ℕ in atTop,
          (((n : ℝ) - 3) / (2 * (n : ℝ))) * ((n : ℝ) * Real.log (1 - z ^ 2 / (n : ℝ))) =
            (((n : ℝ) - 3) / 2) * Real.log (1 - z ^ 2 / (n : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      rw [show -(z ^ 2) / 2 = (1 / 2 : ℝ) * -(z ^ 2) by ring]
      exact hprod.congr' hev
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp harg
    obtain ⟨N, hN⟩ := exists_nat_gt (z ^ 2)
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hNn : N ≤ n := le_trans (le_max_left N 1) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hzn : z ^ 2 < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hNn)
    have hbase : 0 < 1 - z ^ 2 / (n : ℝ) := sub_pos.mpr ((div_lt_one hn_pos).mpr hzn)
    rw [Function.comp_apply, Real.rpow_def_of_pos hbase (((n : ℝ) - 3) / 2), mul_comm]
  -- Step 3: Multiply the two limits.
  refine (hS_lim.mul hexp_lim).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_ybar : Real.sqrt ybar ≠ 0 := (Real.sqrt_pos.mpr hybar).ne'
  have hsqrt_n : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hnorm : Real.sqrt (ybar / (n : ℝ)) * priceChangeNormConst n ybar =
      (Real.sqrt (n : ℝ) * sinPowIntegral (n - 2))⁻¹ := by
    unfold priceChangeNormConst
    rw [Real.sqrt_div hybar.le]
    field_simp [hsqrt_ybar, hsqrt_n]
  have harg : (z * Real.sqrt (ybar / (n : ℝ))) ^ 2 / ybar = z ^ 2 / (n : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hybar.le hn_pos.le)]
    field_simp [hybar.ne']
  unfold priceChangeDensity
  rw [← mul_assoc, hnorm, harg]

end Proposition5

end AlvarezLippiMenuCost
