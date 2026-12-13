/-
Copyright (c) 2026 Alvarez-Lippi 2014 Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Squared Bessel First Hitting Times & Stationary Radial Distribution (Propositions 3–4)

Formalization of Propositions 3 and 4 of Alvarez & Lippi (2014),
"Price Setting with Menu Cost for Multiproduct Firms" (*Econometrica* 82(1): 89–135):

- `expected_hitting_time_ode`, `adjustment_frequency_formula`,
  `hitting_time_second_moment_ode`, `duration_variance_and_cv` (**Proposition 3**):
  Exact backward ODE solutions (with uniqueness) for the first and second moments
  of the Squared Bessel first hitting time `τ_ybar`, adjustment frequency `N_a(n) = n σ^2 / ybar`,
  duration variance `Var(τ) = (2 / (n + 2)) * T(0)^2`, and `CV^2(τ) = 2 / (n + 2) → 0`.
- `stationary_density_kfe`, `stationary_density_pos`, `stationary_density_boundary`,
  `stationary_density_integrates_one`, `stationary_expected_sq_gap` (**Proposition 4**):
  Exact closed-form stationary radial density `h_n(y)` on `(0, ybar)` for all `n ≥ 1`
  (`n = 1`, `n = 2`, `n ≥ 3`), Fokker-Planck / Kolmogorov Forward ODE, positivity,
  unit integral, and exact stationary second moment `E[y] = (n / (2 * (n + 2))) * ybar`.
-/

noncomputable section

open scoped Real Topology
open Filter Set intervalIntegral MeasureTheory

namespace AlvarezLippiMenuCost

/-! ### Part 1: Proposition 3 — Squared Bessel First Hitting Time Moments -/

section Proposition3

/-- Expected first hitting time `T(y) = (ybar - y) / (n * σ^2)` starting from `y ∈ [0, ybar]`. -/
def expectedHittingTime (n : ℕ) (σ ybar y : ℝ) : ℝ :=
  (ybar - y) / ((n : ℝ) * σ ^ 2)

/-- Adjustment frequency `N_a(n) = n * σ^2 / ybar = 1 / T(0)`. -/
def adjustmentFrequency (n : ℕ) (σ ybar : ℝ) : ℝ :=
  (n : ℝ) * σ ^ 2 / ybar

/-- Second moment of the first hitting time starting from `y ∈ [0, ybar]`:
`T_2(y) = ((n + 4) * ybar^2 - 2 * (n + 2) * ybar * y + n * y^2) / (n^2 * (n + 2) * σ^4)`. -/
def hittingTimeSecondMoment (n : ℕ) (σ ybar y : ℝ) : ℝ :=
  (((n : ℝ) + 4) * ybar ^ 2 - 2 * ((n : ℝ) + 2) * ybar * y + (n : ℝ) * y ^ 2) /
    ((n : ℝ) ^ 2 * ((n : ℝ) + 2) * σ ^ 4)

/-- Variance of time between adjustments `Var(τ) = T_2(0) - T(0)^2`. -/
def durationVariance (n : ℕ) (σ ybar : ℝ) : ℝ :=
  hittingTimeSecondMoment n σ ybar 0 - (expectedHittingTime n σ ybar 0) ^ 2

/-- Squared coefficient of variation `CV^2(τ) = Var(τ) / T(0)^2`. -/
def durationCVSq (n : ℕ) (σ ybar : ℝ) : ℝ :=
  durationVariance n σ ybar / (expectedHittingTime n σ ybar 0) ^ 2

/-- Uniqueness for the homogeneous Squared Bessel backward ODE
`2 * y * D''(y) + n * D'(y) = 0` on `(0, ybar)` with `D(ybar) = 0` and `D, D'` continuous on `[0, ybar]`. -/
lemma radial_ode_uniqueness (n : ℕ) (hn : 0 < n) {ybar : ℝ} (hybar : 0 < ybar)
    {D D' D'' : ℝ → ℝ}
    (hD_cont : ContinuousOn D (Icc 0 ybar))
    (hD'_cont : ContinuousOn D' (Icc 0 ybar))
    (hD : ∀ y ∈ Icc 0 ybar, HasDerivAt D (D' y) y)
    (hD' : ∀ y ∈ Ioo 0 ybar, HasDerivAt D' (D'' y) y)
    (h_end : D ybar = 0)
    (h_ode : ∀ y ∈ Ioo 0 ybar, 2 * y * D'' y + (n : ℝ) * D' y = 0) :
    ∀ y ∈ Icc 0 ybar, D y = 0 := by
  let Φ : ℝ → ℝ := fun y => y ^ ((n : ℝ) / 2) * D' y
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn2_pos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have hΦ_cont : ContinuousOn Φ (Icc 0 ybar) := by
    refine (ContinuousOn.rpow_const continuousOn_id fun y hy => ?_).mul hD'_cont
    right
    exact hn2_pos.le
  have hΦ_deriv : ∀ y ∈ Ioo 0 ybar, HasDerivAt Φ 0 y := by
    intro y hy
    have hy_pos : 0 < y := hy.1
    have hpow : HasDerivAt (fun t : ℝ => t ^ ((n : ℝ) / 2))
        (((n : ℝ) / 2) * y ^ ((n : ℝ) / 2 - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy_pos.ne')
    have hmul := hpow.mul (hD' y hy)
    have hzero : (((n : ℝ) / 2) * y ^ ((n : ℝ) / 2 - 1)) * D' y +
        y ^ ((n : ℝ) / 2) * D'' y = 0 := by
      have hpow_split : y ^ ((n : ℝ) / 2) = y * y ^ ((n : ℝ) / 2 - 1) := by
        rw [← Real.rpow_one_add' hy_pos.le (by linarith)]
        congr 1
        ring
      rw [hpow_split]
      have hode_y := h_ode y hy
      calc
        (((n : ℝ) / 2) * y ^ ((n : ℝ) / 2 - 1)) * D' y +
            y * y ^ ((n : ℝ) / 2 - 1) * D'' y
            = (y ^ ((n : ℝ) / 2 - 1) / 2) * (2 * y * D'' y + (n : ℝ) * D' y) := by ring
        _ = 0 := by rw [hode_y, mul_zero]
    have hfun : (fun t : ℝ => t ^ ((n : ℝ) / 2)) * D' = Φ := rfl
    rw [hfun] at hmul
    exact hmul.congr_deriv hzero
  have hΦ_const : ∀ y ∈ Icc 0 ybar, Φ y = Φ 0 := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
    · rfl
    · have hΦ_lim : Tendsto Φ (𝓝[>] 0) (𝓝 (Φ 0)) :=
        (hΦ_cont 0 (left_mem_Icc.mpr hybar.le)).tendsto.mono_left
          (le_inf nhdsWithin_le_nhds
            (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hybar) Ioo_subset_Icc_self)))
      have hΦ_eq_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Φ ε = Φ y := by
        filter_upwards [Ioo_mem_nhdsGT hy_pos] with ε hε
        have hcont_sub : ContinuousOn Φ (Icc ε y) :=
          hΦ_cont.mono (Icc_subset_Icc hε.1.le hy.2)
        have hderiv_sub : ∀ z ∈ Ico ε y, HasDerivWithinAt Φ 0 (Ici z) z := fun z hz =>
          (hΦ_deriv z ⟨lt_of_lt_of_le hε.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩).hasDerivWithinAt
        exact (constant_of_has_deriv_right_zero hcont_sub hderiv_sub y
          (right_mem_Icc.mpr hε.2.le)).symm
      exact (tendsto_nhds_unique hΦ_lim
        (tendsto_const_nhds.congr' (hΦ_eq_ev.mono fun _ h => h.symm))).symm
  have hΦ0 : Φ 0 = 0 := by
    simp [Φ, Real.zero_rpow hn2_pos.ne']
  have hD'_zero : ∀ y ∈ Icc 0 ybar, D' y = 0 := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
    · have hlim : Tendsto D' (𝓝[>] 0) (𝓝 (D' 0)) :=
        (hD'_cont 0 (left_mem_Icc.mpr hybar.le)).tendsto.mono_left
          (le_inf nhdsWithin_le_nhds
            (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hybar) Ioo_subset_Icc_self)))
      have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), D' z = 0 := by
        filter_upwards [Ioo_mem_nhdsGT hybar] with z hz
        have hΦz := hΦ_const z (Ioo_subset_Icc_self hz)
        rw [hΦ0] at hΦz
        have hpow_pos : 0 < z ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hz.1 _
        exact (mul_eq_zero.mp hΦz).resolve_left hpow_pos.ne'
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ hz => hz.symm))
    · have hΦy := hΦ_const y hy
      rw [hΦ0] at hΦy
      have hpow_pos : 0 < y ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hy_pos _
      exact (mul_eq_zero.mp hΦy).resolve_left hpow_pos.ne'
  intro y hy
  have hconst_D : ∀ z ∈ Icc 0 ybar, D z = D 0 :=
    constant_of_has_deriv_right_zero hD_cont fun z hz => by
      have hzIcc := Ico_subset_Icc_self hz
      simpa [hD'_zero z hzIcc] using (hD z hzIcc).hasDerivWithinAt
  have hD_eq_end : D y = D ybar :=
    (hconst_D y hy).trans (hconst_D ybar (right_mem_Icc.mpr hybar.le)).symm
  rwa [h_end] at hD_eq_end

/-- **Proposition 3(a)**: `T(y) = (ybar - y) / (n * σ^2)` solves the backward hitting-time ODE
`2 * σ^2 * y * T''(y) + n * σ^2 * T'(y) = -1` with `T(ybar) = 0`, and is the unique `C^1([0, ybar])`
solution twice differentiable on `(0, ybar)`. -/
theorem expected_hitting_time_ode (n : ℕ) (hn : 0 < n) {σ ybar : ℝ}
    (hσ : 0 < σ) (hybar : 0 < ybar) :
    (∀ y : ℝ,
      2 * σ ^ 2 * y * iteratedDeriv 2 (expectedHittingTime n σ ybar) y +
        (n : ℝ) * σ ^ 2 * deriv (expectedHittingTime n σ ybar) y = -1) ∧
    expectedHittingTime n σ ybar ybar = 0 ∧
    (∀ S S' S'' : ℝ → ℝ,
      ContinuousOn S (Icc 0 ybar) →
      ContinuousOn S' (Icc 0 ybar) →
      (∀ y ∈ Icc 0 ybar, HasDerivAt S (S' y) y) →
      (∀ y ∈ Ioo 0 ybar, HasDerivAt S' (S'' y) y) →
      S ybar = 0 →
      (∀ y ∈ Ioo 0 ybar, 2 * σ ^ 2 * y * S'' y + (n : ℝ) * σ ^ 2 * S' y = -1) →
      ∀ y ∈ Icc 0 ybar, S y = expectedHittingTime n σ ybar y) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hd : ∀ y : ℝ, HasDerivAt (expectedHittingTime n σ ybar) (-1 / ((n : ℝ) * σ ^ 2)) y := by
    intro y
    have h_eq : expectedHittingTime n σ ybar = fun t : ℝ => (ybar + -t) / ((n : ℝ) * σ ^ 2) := by
      ext t
      simp [expectedHittingTime, sub_eq_add_neg]
    rw [h_eq]
    have h := ((hasDerivAt_id y).neg.const_add ybar).div_const ((n : ℝ) * σ ^ 2)
    exact h.congr_deriv (by ring)
  refine ⟨?_, ?_, ?_⟩
  · intro y
    have h1 : deriv (expectedHittingTime n σ ybar) = fun _ => -1 / ((n : ℝ) * σ ^ 2) :=
      funext fun z => (hd z).deriv
    have h2 : iteratedDeriv 2 (expectedHittingTime n σ ybar) y = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, h1, deriv_const]
    rw [h1, h2]
    field_simp
    ring
  · simp [expectedHittingTime]
  · intro S S' S'' hS_cont hS'_cont hS hS' hS_end hS_ode y hy
    let D := fun z => S z - expectedHittingTime n σ ybar z
    let D' := fun z => S' z - (-1 / ((n : ℝ) * σ ^ 2))
    let D'' := fun z => S'' z - 0
    have hT_cont : ContinuousOn (expectedHittingTime n σ ybar) (Icc 0 ybar) := by
      intro z _
      exact (hd z).continuousAt.continuousWithinAt
    have hD_deriv : ∀ z ∈ Icc 0 ybar, HasDerivAt D (D' z) z := fun z hz => by
      have hsub := (hS z hz).sub (hd z)
      exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hD'_deriv : ∀ z ∈ Ioo 0 ybar, HasDerivAt D' (D'' z) z := fun z hz => by
      have hsub := (hS' z hz).sub (hasDerivAt_const z (-1 / ((n : ℝ) * σ ^ 2)))
      exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hD_zero : D y = 0 := by
      refine radial_ode_uniqueness n hn hybar
        (hS_cont.sub hT_cont) (hS'_cont.sub continuousOn_const)
        hD_deriv hD'_deriv
        (by simp [hS_end, expectedHittingTime])
        (fun z hz => ?_) y hy
      have hz_ode := hS_ode z hz
      have hcalc : 2 * z * D'' z + (n : ℝ) * D' z =
          (2 * σ ^ 2 * z * S'' z + (n : ℝ) * σ ^ 2 * S' z + 1) / σ ^ 2 := by
        dsimp only [D', D'']
        field_simp
        ring
      change 2 * z * D'' z + (n : ℝ) * D' z = 0
      rw [hcalc, hz_ode]
      simp
    exact sub_eq_zero.mp hD_zero

/-- **Proposition 3(b)**: Adjustment frequency `N_a(n) = 1 / T(0) = n * σ^2 / ybar`. -/
theorem adjustment_frequency_formula (n : ℕ) (_hn : 0 < n) {σ ybar : ℝ}
    (_hσ : 0 < σ) (_hybar : 0 < ybar) :
    adjustmentFrequency n σ ybar = (expectedHittingTime n σ ybar 0)⁻¹ ∧
      adjustmentFrequency n σ ybar = (n : ℝ) * σ ^ 2 / ybar := by
  refine ⟨?_, rfl⟩
  unfold adjustmentFrequency expectedHittingTime
  rw [sub_zero, inv_div]

/-- **Proposition 3(c)**: Second moment `T_2(y)` solves the backward ODE
`2 * σ^2 * y * T_2''(y) + n * σ^2 * T_2'(y) = -2 * T(y)` with `T_2(ybar) = 0`, gives
`T_2(0) = ((n + 4) * ybar^2) / (n^2 * (n + 2) * σ^4)`, and is unique. -/
theorem hitting_time_second_moment_ode (n : ℕ) (hn : 0 < n) {σ ybar : ℝ}
    (hσ : 0 < σ) (hybar : 0 < ybar) :
    (∀ y : ℝ,
      2 * σ ^ 2 * y * iteratedDeriv 2 (hittingTimeSecondMoment n σ ybar) y +
        (n : ℝ) * σ ^ 2 * deriv (hittingTimeSecondMoment n σ ybar) y =
        -2 * expectedHittingTime n σ ybar y) ∧
    hittingTimeSecondMoment n σ ybar ybar = 0 ∧
    hittingTimeSecondMoment n σ ybar 0 =
      (((n : ℝ) + 4) * ybar ^ 2) / ((n : ℝ) ^ 2 * ((n : ℝ) + 2) * σ ^ 4) ∧
    (∀ S S' S'' : ℝ → ℝ,
      ContinuousOn S (Icc 0 ybar) →
      ContinuousOn S' (Icc 0 ybar) →
      (∀ y ∈ Icc 0 ybar, HasDerivAt S (S' y) y) →
      (∀ y ∈ Ioo 0 ybar, HasDerivAt S' (S'' y) y) →
      S ybar = 0 →
      (∀ y ∈ Ioo 0 ybar, 2 * σ ^ 2 * y * S'' y + (n : ℝ) * σ ^ 2 * S' y =
        -2 * expectedHittingTime n σ ybar y) →
      ∀ y ∈ Icc 0 ybar, S y = hittingTimeSecondMoment n σ ybar y) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hσ4 : σ ^ 4 ≠ 0 := pow_ne_zero 4 hσ.ne'
  let T₂' : ℝ → ℝ := fun y =>
    (-2 * ((n : ℝ) + 2) * ybar + 2 * (n : ℝ) * y) / ((n : ℝ) ^ 2 * ((n : ℝ) + 2) * σ ^ 4)
  let T₂'' : ℝ := 2 * (n : ℝ) / ((n : ℝ) ^ 2 * ((n : ℝ) + 2) * σ ^ 4)
  have hd1 : ∀ y : ℝ, HasDerivAt (hittingTimeSecondMoment n σ ybar) (T₂' y) y := by
    intro y
    unfold hittingTimeSecondMoment
    have hnum : HasDerivAt
        (fun t : ℝ => (((n : ℝ) + 4) * ybar ^ 2 - 2 * ((n : ℝ) + 2) * ybar * t + (n : ℝ) * t ^ 2))
        (0 - 2 * ((n : ℝ) + 2) * ybar * 1 + (n : ℝ) * (2 * y)) y := by
      have ha : HasDerivAt
          (fun t : ℝ => ((n : ℝ) + 4) * ybar ^ 2 + -(2 * ((n : ℝ) + 2) * ybar) * t)
          (-(2 * ((n : ℝ) + 2) * ybar)) y := by
        simpa using ((hasDerivAt_id y).const_mul (-(2 * ((n : ℝ) + 2) * ybar))).const_add
          (((n : ℝ) + 4) * ybar ^ 2)
      have hb : HasDerivAt (fun t : ℝ => (n : ℝ) * t ^ 2) ((n : ℝ) * (2 * y)) y := by
        simpa using (hasDerivAt_pow 2 y).const_mul (n : ℝ)
      have hsum : HasDerivAt
          (fun t : ℝ => (((n : ℝ) + 4) * ybar ^ 2 - 2 * ((n : ℝ) + 2) * ybar * t + (n : ℝ) * t ^ 2))
          (-(2 * ((n : ℝ) + 2) * ybar) + (n : ℝ) * (2 * y)) y :=
        (ha.add hb).congr_of_eventuallyEq (Eventually.of_forall fun t => by dsimp; ring)
      exact hsum.congr_deriv (by ring)
    convert hnum.div_const ((n : ℝ) ^ 2 * ((n : ℝ) + 2) * σ ^ 4) using 1
    dsimp only [T₂']
    ring
  have hd2 : ∀ y : ℝ, HasDerivAt T₂' T₂'' y := by
    intro y
    dsimp only [T₂', T₂'']
    have hnum : HasDerivAt (fun t : ℝ => -2 * ((n : ℝ) + 2) * ybar + 2 * (n : ℝ) * t)
        (2 * (n : ℝ)) y := by
      simpa using ((hasDerivAt_id y).const_mul (2 * (n : ℝ))).const_add (-2 * ((n : ℝ) + 2) * ybar)
    exact hnum.div_const ((n : ℝ) ^ 2 * ((n : ℝ) + 2) * σ ^ 4)
  have h_ode : ∀ y : ℝ,
      2 * σ ^ 2 * y * iteratedDeriv 2 (hittingTimeSecondMoment n σ ybar) y +
        (n : ℝ) * σ ^ 2 * deriv (hittingTimeSecondMoment n σ ybar) y =
        -2 * expectedHittingTime n σ ybar y := by
    intro y
    have h1 : deriv (hittingTimeSecondMoment n σ ybar) = T₂' := funext fun z => (hd1 z).deriv
    have h2 : iteratedDeriv 2 (hittingTimeSecondMoment n σ ybar) y = T₂'' := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
      exact (hd2 y).deriv
    rw [h1, h2]
    dsimp only [T₂', T₂'']
    unfold expectedHittingTime
    field_simp
    ring
  have h_end : hittingTimeSecondMoment n σ ybar ybar = 0 := by
    unfold hittingTimeSecondMoment
    have hnum : (((n : ℝ) + 4) * ybar ^ 2 - 2 * ((n : ℝ) + 2) * ybar * ybar + (n : ℝ) * ybar ^ 2) = 0 := by
      ring
    rw [hnum, zero_div]
  have h_zero : hittingTimeSecondMoment n σ ybar 0 =
      (((n : ℝ) + 4) * ybar ^ 2) / ((n : ℝ) ^ 2 * ((n : ℝ) + 2) * σ ^ 4) := by
    unfold hittingTimeSecondMoment
    simp
  refine ⟨h_ode, h_end, h_zero, ?_⟩
  intro S S' S'' hS_cont hS'_cont hS hS' hS_end hS_ode y hy
  let D := fun z => S z - hittingTimeSecondMoment n σ ybar z
  let D' := fun z => S' z - T₂' z
  let D'' := fun z => S'' z - T₂''
  have hT2_cont : ContinuousOn (hittingTimeSecondMoment n σ ybar) (Icc 0 ybar) := by
    intro z _
    exact (hd1 z).continuousAt.continuousWithinAt
  have hT2'_cont : ContinuousOn T₂' (Icc 0 ybar) := by
    intro z _
    exact (hd2 z).continuousAt.continuousWithinAt
  have hD_deriv : ∀ z ∈ Icc 0 ybar, HasDerivAt D (D' z) z := fun z hz => by
    have hsub := (hS z hz).sub (hd1 z)
    exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hD'_deriv : ∀ z ∈ Ioo 0 ybar, HasDerivAt D' (D'' z) z := fun z hz => by
    have hsub := (hS' z hz).sub (hd2 z)
    exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hD_zero : D y = 0 := by
    refine radial_ode_uniqueness n hn hybar
      (hS_cont.sub hT2_cont) (hS'_cont.sub hT2'_cont)
      hD_deriv hD'_deriv
      (by simp [hS_end, h_end])
      (fun z hz => ?_) y hy
    have hz_S := hS_ode z hz
    have hz_T2 : 2 * σ ^ 2 * z * T₂'' + (n : ℝ) * σ ^ 2 * T₂' z =
        -2 * expectedHittingTime n σ ybar z := by
      have ho := h_ode z
      have h1 : deriv (hittingTimeSecondMoment n σ ybar) = T₂' := funext fun w => (hd1 w).deriv
      have h2 : iteratedDeriv 2 (hittingTimeSecondMoment n σ ybar) z = T₂'' := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
        exact (hd2 z).deriv
      rwa [h1, h2] at ho
    have hsub : 2 * σ ^ 2 * z * D'' z + (n : ℝ) * σ ^ 2 * D' z = 0 := by
      dsimp only [D', D'']
      linarith
    have hcalc : 2 * z * D'' z + (n : ℝ) * D' z =
        (2 * σ ^ 2 * z * D'' z + (n : ℝ) * σ ^ 2 * D' z) / σ ^ 2 := by
      field_simp
    change 2 * z * D'' z + (n : ℝ) * D' z = 0
    rw [hcalc, hsub, zero_div]
  exact sub_eq_zero.mp hD_zero

/-- **Proposition 3(d)**: Exact duration variance `Var(τ) = (2 / (n + 2)) * T(0)^2`,
`CV^2(τ) = 2 / (n + 2)`, strict monotonicity decreasing in `n`, and `CV^2(τ) → 0` as `n → ∞`. -/
theorem duration_variance_and_cv (n : ℕ) (hn : 0 < n) {σ ybar : ℝ}
    (hσ : 0 < σ) (hybar : 0 < ybar) :
    durationVariance n σ ybar = (2 / ((n : ℝ) + 2)) * (expectedHittingTime n σ ybar 0) ^ 2 ∧
    durationCVSq n σ ybar = 2 / ((n : ℝ) + 2) ∧
    StrictAnti (fun m : ℕ => (2 : ℝ) / ((m : ℝ) + 2)) ∧
    Tendsto (fun m : ℕ => (2 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hT_pos : 0 < expectedHittingTime n σ ybar 0 := by
    unfold expectedHittingTime
    rw [sub_zero]
    positivity
  have hvar : durationVariance n σ ybar = (2 / ((n : ℝ) + 2)) * (expectedHittingTime n σ ybar 0) ^ 2 := by
    unfold durationVariance hittingTimeSecondMoment expectedHittingTime
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := hn2_pos.ne'
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    field_simp
    ring
  have hcv : durationCVSq n σ ybar = 2 / ((n : ℝ) + 2) := by
    unfold durationCVSq
    rw [hvar, mul_div_cancel_right₀ _ (pow_ne_zero 2 hT_pos.ne')]
  have hanti : StrictAnti (fun m : ℕ => (2 : ℝ) / ((m : ℝ) + 2)) := by
    intro a b hab
    have hab' : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
    exact div_lt_div_of_pos_left two_pos (by positivity) (by linarith)
  have htend : Tendsto (fun m : ℕ => (2 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  exact ⟨hvar, hcv, hanti, htend⟩

end Proposition3

/-! ### Part 2: Proposition 4 — Stationary Radial Density & Fokker-Planck Equation -/

section Proposition4

/-- Exact closed-form stationary radial density `h_n(y)` on `(0, ybar)` for `n ≥ 1`:
- `n = 1`: `(1 / ybar) * (√(ybar / y) - 1)`
- `n = 2`: `(1 / ybar) * log (ybar / y)`
- `n ≥ 3`: `(n / ((n - 2) * ybar)) * (1 - (y / ybar)^((n - 2) / 2))`. -/
def stationaryDensity (n : ℕ) (ybar y : ℝ) : ℝ :=
  if n = 1 then (1 / ybar) * (Real.sqrt (ybar / y) - 1)
  else if n = 2 then (1 / ybar) * Real.log (ybar / y)
  else ((n : ℝ) / (((n : ℝ) - 2) * ybar)) * (1 - (y / ybar) ^ (((n : ℝ) - 2) / 2))

/-- Boundary vanishing `h_n(ybar) = 0` for all `n ≥ 1` and `ybar > 0`. -/
theorem stationary_density_boundary (n : ℕ) (hn : 1 ≤ n) {ybar : ℝ} (hybar : 0 < ybar) :
    stationaryDensity n ybar ybar = 0 := by
  unfold stationaryDensity
  by_cases h1 : n = 1
  · simp [h1, hybar.ne']
  · by_cases h2 : n = 2
    · simp [h1, h2, hybar.ne']
    · simp [h1, h2, hybar.ne']

/-- Positivity `h_n(y) > 0` on `(0, ybar)` for all `n ≥ 1`. -/
theorem stationary_density_pos (n : ℕ) (hn : 1 ≤ n) {ybar y : ℝ}
    (hybar : 0 < ybar) (hy : y ∈ Ioo 0 ybar) :
    0 < stationaryDensity n ybar y := by
  unfold stationaryDensity
  by_cases h1 : n = 1
  · rw [if_pos h1]
    have hgt : 1 < ybar / y := (one_lt_div hy.1).mpr hy.2
    have hsqrt : 1 < Real.sqrt (ybar / y) := by
      simpa using Real.sqrt_lt_sqrt zero_le_one hgt
    exact mul_pos (one_div_pos.mpr hybar) (sub_pos.mpr hsqrt)
  · by_cases h2 : n = 2
    · rw [if_neg h1, if_pos h2]
      have hgt : 1 < ybar / y := (one_lt_div hy.1).mpr hy.2
      exact mul_pos (one_div_pos.mpr hybar) (Real.log_pos hgt)
    · rw [if_neg h1, if_neg h2]
      have hn3 : 3 ≤ n := by omega
      have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        linarith
      have hpow_pos : (0 : ℝ) < ((n : ℝ) - 2) / 2 := by positivity
      have hdiv_lt : y / ybar < 1 := (div_lt_one hybar).mpr hy.2
      have hdiv_nonneg : 0 ≤ y / ybar := (div_pos hy.1 hybar).le
      have hrpow_lt : (y / ybar) ^ (((n : ℝ) - 2) / 2) < 1 :=
        Real.rpow_lt_one hdiv_nonneg hdiv_lt hpow_pos
      have hn_pos : (0 : ℝ) < n := by positivity
      exact mul_pos (div_pos hn_pos (mul_pos hn2_pos hybar)) (sub_pos.mpr hrpow_lt)

/-- **Proposition 4(a)**: For every `n ≥ 1`, `h_n` satisfies the Kolmogorov Forward /
Fokker-Planck ODE `(2 * y * h_n)'' - n * h_n' = 0` on `(0, ybar)`. -/
theorem stationary_density_kfe (n : ℕ) (hn : 1 ≤ n) {ybar y : ℝ}
    (hybar : 0 < ybar) (hy : y ∈ Ioo 0 ybar) :
    iteratedDeriv 2 (fun t : ℝ => 2 * t * stationaryDensity n ybar t) y -
      (n : ℝ) * deriv (stationaryDensity n ybar) y = 0 := by
  have hy_pos : 0 < y := hy.1
  have hy_ne : y ≠ 0 := hy_pos.ne'
  have hybar_ne : ybar ≠ 0 := hybar.ne'
  by_cases h1 : n = 1
  · subst h1
    let g : ℝ → ℝ := fun t => (1 / ybar) * (Real.sqrt ybar * t ^ (-1 / 2 : ℝ) - 1)
    let g' : ℝ → ℝ := fun t => (1 / ybar) * (Real.sqrt ybar * ((-1 / 2 : ℝ) * t ^ (-3 / 2 : ℝ)))
    let F : ℝ → ℝ := fun t => 2 * t * g t
    let F' : ℝ → ℝ := fun t => (1 / ybar) * (Real.sqrt ybar * t ^ (-1 / 2 : ℝ) - 2)
    let F'' : ℝ → ℝ := fun t => (1 / ybar) * (Real.sqrt ybar * ((-1 / 2 : ℝ) * t ^ (-3 / 2 : ℝ)))
    have h_agree : stationaryDensity 1 ybar =ᶠ[𝓝 y] g := by
      filter_upwards [Ioi_mem_nhds hy_pos] with t ht
      unfold stationaryDensity
      simp only [↓reduceIte]
      dsimp only [g]
      rw [Real.sqrt_div hybar.le, Real.sqrt_eq_rpow t, div_eq_mul_inv (Real.sqrt ybar) _,
        ← Real.rpow_neg ht.le, neg_div]
    have hF_agree : (fun t : ℝ => 2 * t * stationaryDensity 1 ybar t) =ᶠ[𝓝 y] F :=
      h_agree.mono fun t ht => by dsimp only [F]; rw [ht]
    have hg_deriv : HasDerivAt g (g' y) y := by
      have hp : HasDerivAt (fun t : ℝ => t ^ (-1 / 2 : ℝ)) ((-1 / 2 : ℝ) * y ^ (-1 / 2 - 1 : ℝ)) y :=
        Real.hasDerivAt_rpow_const (Or.inl hy_ne)
      have h1' : HasDerivAt (fun t : ℝ => Real.sqrt ybar * t ^ (-1 / 2 : ℝ) - 1)
          (Real.sqrt ybar * ((-1 / 2 : ℝ) * y ^ (-3 / 2 : ℝ))) y := by
        simpa [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num] using
          (hp.const_mul (Real.sqrt ybar)).sub_const 1
      exact h1'.const_mul (1 / ybar)
    have hF_deriv : ∀ᶠ t in 𝓝 y, HasDerivAt F (F' t) t := by
      filter_upwards [Ioi_mem_nhds hy_pos] with t ht
      have hmul : F t = (1 / ybar) * (2 * Real.sqrt ybar * t ^ (1 / 2 : ℝ) - 2 * t) := by
        dsimp only [F, g]
        have ht1 : t * t ^ (-1 / 2 : ℝ) = t ^ (1 / 2 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one t]
          rw [← Real.rpow_add ht]
          norm_num
        calc
          2 * t * ((1 / ybar) * (Real.sqrt ybar * t ^ (-1 / 2 : ℝ) - 1))
              = (1 / ybar) * (2 * Real.sqrt ybar * (t * t ^ (-1 / 2 : ℝ)) - 2 * t) := by ring
          _ = (1 / ybar) * (2 * Real.sqrt ybar * t ^ (1 / 2 : ℝ) - 2 * t) := by rw [ht1]
      have hd_lin : HasDerivAt (fun s : ℝ => (1 / ybar) * (2 * Real.sqrt ybar * s ^ (1 / 2 : ℝ) - 2 * s))
          ((1 / ybar) * (2 * Real.sqrt ybar * ((1 / 2 : ℝ) * t ^ (1 / 2 - 1 : ℝ)) - 2)) t := by
        have hp := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl ht.ne')
        have hd_sub := ((hp.const_mul (2 * Real.sqrt ybar)).sub ((hasDerivAt_id t).const_mul 2)).const_mul (1 / ybar)
        exact (hd_sub.congr_of_eventuallyEq (Eventually.of_forall fun s => by dsimp)).congr_deriv (by ring)
      have hF_ev : F =ᶠ[𝓝 t] fun s => (1 / ybar) * (2 * Real.sqrt ybar * s ^ (1 / 2 : ℝ) - 2 * s) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        dsimp only [F, g]
        have hs1 : s * s ^ (-1 / 2 : ℝ) = s ^ (1 / 2 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one s]
          rw [← Real.rpow_add hs]
          norm_num
        calc
          2 * s * ((1 / ybar) * (Real.sqrt ybar * s ^ (-1 / 2 : ℝ) - 1))
              = (1 / ybar) * (2 * Real.sqrt ybar * (s * s ^ (-1 / 2 : ℝ)) - 2 * s) := by ring
          _ = (1 / ybar) * (2 * Real.sqrt ybar * s ^ (1 / 2 : ℝ) - 2 * s) := by rw [hs1]
      refine (hd_lin.congr_of_eventuallyEq hF_ev).congr_deriv ?_
      dsimp only [F']
      rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
      ring
    have hF'_deriv : HasDerivAt F' (F'' y) y := by
      have hp : HasDerivAt (fun t : ℝ => t ^ (-1 / 2 : ℝ)) ((-1 / 2 : ℝ) * y ^ (-1 / 2 - 1 : ℝ)) y :=
        Real.hasDerivAt_rpow_const (Or.inl hy_ne)
      have h1' : HasDerivAt (fun t : ℝ => Real.sqrt ybar * t ^ (-1 / 2 : ℝ) - 2)
          (Real.sqrt ybar * ((-1 / 2 : ℝ) * y ^ (-3 / 2 : ℝ))) y := by
        simpa [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num] using
          (hp.const_mul (Real.sqrt ybar)).sub_const 2
      exact h1'.const_mul (1 / ybar)
    have hderiv_g : deriv (stationaryDensity 1 ybar) y = g' y := by
      rw [EventuallyEq.deriv_eq h_agree, hg_deriv.deriv]
    have hderiv_F2 : deriv (fun t : ℝ => 2 * t * stationaryDensity 1 ybar t) =ᶠ[𝓝 y] F' := by
      filter_upwards [Ioi_mem_nhds hy_pos, hF_deriv] with t ht htd
      have h_eq_t : (fun s : ℝ => 2 * s * stationaryDensity 1 ybar s) =ᶠ[𝓝 t] F := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        unfold stationaryDensity
        simp only [↓reduceIte]
        dsimp only [F, g]
        rw [Real.sqrt_div hybar.le, Real.sqrt_eq_rpow s, div_eq_mul_inv (Real.sqrt ybar) _,
          ← Real.rpow_neg hs.le, neg_div]
      rw [EventuallyEq.deriv_eq h_eq_t, htd.deriv]
    rw [iteratedDeriv_succ, iteratedDeriv_one, EventuallyEq.deriv_eq hderiv_F2, hF'_deriv.deriv,
      hderiv_g]
    dsimp only [F'', g']
    norm_num
  · by_cases h2 : n = 2
    · subst h2
      let g : ℝ → ℝ := fun t => (1 / ybar) * (Real.log ybar - Real.log t)
      let g' : ℝ → ℝ := fun t => -(1 / (ybar * t))
      let F : ℝ → ℝ := fun t => 2 * t * g t
      let F' : ℝ → ℝ := fun t => (2 / ybar) * (Real.log ybar - Real.log t - 1)
      let F'' : ℝ → ℝ := fun t => -(2 / (ybar * t))
      have h_agree : stationaryDensity 2 ybar =ᶠ[𝓝 y] g := by
        filter_upwards [Ioi_mem_nhds hy_pos] with t ht
        unfold stationaryDensity
        simp only [OfNat.ofNat_ne_one, ↓reduceIte]
        dsimp only [g]
        rw [Real.log_div hybar_ne ht.ne']
      have hF_agree : (fun t : ℝ => 2 * t * stationaryDensity 2 ybar t) =ᶠ[𝓝 y] F :=
        h_agree.mono fun t ht => by dsimp only [F]; rw [ht]
      have hg_deriv : HasDerivAt g (g' y) y := by
        have hlog : HasDerivAt Real.log (y⁻¹) y := Real.hasDerivAt_log hy_ne
        have hsub : HasDerivAt (fun t : ℝ => Real.log ybar - Real.log t) (-y⁻¹) y := by
          simpa [sub_eq_add_neg] using hlog.neg.const_add (Real.log ybar)
        convert hsub.const_mul (1 / ybar) using 1
        dsimp only [g']
        field_simp
      have hF_deriv : ∀ᶠ t in 𝓝 y, HasDerivAt F (F' t) t := by
        filter_upwards [Ioi_mem_nhds hy_pos] with t ht
        have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
          simpa using (hasDerivAt_id t).const_mul 2
        have h2' : HasDerivAt g (g' t) t := by
          have hlog : HasDerivAt Real.log (t⁻¹) t := Real.hasDerivAt_log ht.ne'
          have hsub : HasDerivAt (fun s : ℝ => Real.log ybar - Real.log s) (-t⁻¹) t := by
            simpa [sub_eq_add_neg] using hlog.neg.const_add (Real.log ybar)
          convert hsub.const_mul (1 / ybar) using 1
          dsimp only [g']
          field_simp
        convert h1.mul h2' using 1
        dsimp only [F', g, g']
        have ht_ne : t ≠ 0 := ht.ne'
        field_simp
        ring
      have hF'_deriv : HasDerivAt F' (F'' y) y := by
        have hlog : HasDerivAt Real.log (y⁻¹) y := Real.hasDerivAt_log hy_ne
        have hsub : HasDerivAt (fun t : ℝ => Real.log ybar - Real.log t - 1) (-y⁻¹) y := by
          simpa [sub_eq_add_neg] using (hlog.neg.const_add (Real.log ybar)).sub_const 1
        convert hsub.const_mul (2 / ybar) using 1
        dsimp only [F'']
        field_simp
      have hderiv_g : deriv (stationaryDensity 2 ybar) y = g' y := by
        rw [EventuallyEq.deriv_eq h_agree, hg_deriv.deriv]
      have hderiv_F : deriv (fun t : ℝ => 2 * t * stationaryDensity 2 ybar t) =ᶠ[𝓝 y] F' := by
        filter_upwards [Ioi_mem_nhds hy_pos, hF_deriv] with t ht htd
        have h_eq_t : (fun s : ℝ => 2 * s * stationaryDensity 2 ybar s) =ᶠ[𝓝 t] F := by
          filter_upwards [Ioi_mem_nhds ht] with s hs
          unfold stationaryDensity
          simp only [OfNat.ofNat_ne_one, ↓reduceIte]
          dsimp only [F, g]
          rw [Real.log_div hybar_ne hs.ne']
        rw [EventuallyEq.deriv_eq h_eq_t, htd.deriv]
      rw [iteratedDeriv_succ, iteratedDeriv_one, EventuallyEq.deriv_eq hderiv_F, hF'_deriv.deriv,
        hderiv_g]
      dsimp only [F'', g']
      norm_num
      ring
    · have hn3 : 3 ≤ n := by omega
      let α : ℝ := ((n : ℝ) - 2) / 2
      let C : ℝ := (n : ℝ) / (((n : ℝ) - 2) * ybar)
      let g : ℝ → ℝ := fun t => C * (1 - ybar ^ (-α) * t ^ α)
      let g' : ℝ → ℝ := fun t => -(C * α * ybar ^ (-α) * t ^ (α - 1))
      let F : ℝ → ℝ := fun t => 2 * t * g t
      let F' : ℝ → ℝ := fun t => 2 * C * (1 - (α + 1) * ybar ^ (-α) * t ^ α)
      let F'' : ℝ → ℝ := fun t => -(2 * C * α * (α + 1) * ybar ^ (-α) * t ^ (α - 1))
      have hα_pos : 0 < α := by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        dsimp only [α]
        linarith
      have hn_eq_alpha : (n : ℝ) = 2 * (α + 1) := by
        dsimp only [α]
        ring
      have h_agree : stationaryDensity n ybar =ᶠ[𝓝 y] g := by
        filter_upwards [Ioi_mem_nhds hy_pos] with t ht
        unfold stationaryDensity
        simp only [h1, h2, ↓reduceIte]
        dsimp only [g, C, α]
        rw [Real.div_rpow ht.le hybar.le, div_eq_mul_inv (t ^ _) (ybar ^ _),
          ← Real.rpow_neg hybar.le, mul_comm (t ^ _)]
      have hF_agree : (fun t : ℝ => 2 * t * stationaryDensity n ybar t) =ᶠ[𝓝 y] F :=
        h_agree.mono fun t ht => by dsimp only [F]; rw [ht]
      have hg_deriv : HasDerivAt g (g' y) y := by
        have hp := Real.hasDerivAt_rpow_const (p := α) (Or.inl hy_ne)
        have h1' : HasDerivAt (fun t : ℝ => 1 - ybar ^ (-α) * t ^ α)
            (-(ybar ^ (-α) * (α * y ^ (α - 1)))) y := by
          simpa [sub_eq_add_neg] using (hp.const_mul (ybar ^ (-α))).neg.const_add (1 : ℝ)
        convert h1'.const_mul C using 1
        dsimp only [g']
        ring
      have hF_deriv : ∀ᶠ t in 𝓝 y, HasDerivAt F (F' t) t := by
        filter_upwards [Ioi_mem_nhds hy_pos] with t ht
        have hp := Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl ht.ne')
        have h_eq : F =ᶠ[𝓝 t] fun s => 2 * C * (s - ybar ^ (-α) * s ^ (α + 1)) := by
          filter_upwards [Ioi_mem_nhds ht] with s hs
          dsimp only [F, g]
          have hs_pow : s * s ^ α = s ^ (α + 1) := by
            conv_lhs => arg 1; rw [← Real.rpow_one s]
            rw [← Real.rpow_add hs, add_comm]
          calc
            2 * s * (C * (1 - ybar ^ (-α) * s ^ α))
                = 2 * C * (s - ybar ^ (-α) * (s * s ^ α)) := by ring
            _ = 2 * C * (s - ybar ^ (-α) * s ^ (α + 1)) := by rw [hs_pow]
        have hd_lin : HasDerivAt (fun s : ℝ => 2 * C * (s - ybar ^ (-α) * s ^ (α + 1)))
            (2 * C * (1 - ybar ^ (-α) * ((α + 1) * t ^ (α + 1 - 1)))) t := by
          have hs' := ((hasDerivAt_id t).sub (hp.const_mul (ybar ^ (-α)))).const_mul (2 * C)
          exact hs'.congr_of_eventuallyEq (Eventually.of_forall fun s => by dsimp)
        refine (hd_lin.congr_of_eventuallyEq h_eq).congr_deriv ?_
        dsimp only [F']
        simp only [add_sub_cancel_right]
        ring
      have hF'_deriv : HasDerivAt F' (F'' y) y := by
        have hp := Real.hasDerivAt_rpow_const (p := α) (Or.inl hy_ne)
        have h1' : HasDerivAt (fun t : ℝ => 1 - (α + 1) * ybar ^ (-α) * t ^ α)
            (-((α + 1) * ybar ^ (-α) * (α * y ^ (α - 1)))) y := by
          simpa [sub_eq_add_neg] using
            (hp.const_mul ((α + 1) * ybar ^ (-α))).neg.const_add (1 : ℝ)
        convert h1'.const_mul (2 * C) using 1
        dsimp only [F'']
        ring
      have hderiv_g : deriv (stationaryDensity n ybar) y = g' y := by
        rw [EventuallyEq.deriv_eq h_agree, hg_deriv.deriv]
      have hderiv_F : deriv (fun t : ℝ => 2 * t * stationaryDensity n ybar t) =ᶠ[𝓝 y] F' := by
        filter_upwards [Ioi_mem_nhds hy_pos, hF_deriv] with t ht htd
        have h_eq_t : (fun s : ℝ => 2 * s * stationaryDensity n ybar s) =ᶠ[𝓝 t] F := by
          filter_upwards [Ioi_mem_nhds ht] with s hs
          unfold stationaryDensity
          simp only [h1, h2, ↓reduceIte]
          dsimp only [F, g, C, α]
          rw [Real.div_rpow hs.le hybar.le, div_eq_mul_inv (s ^ _) (ybar ^ _),
            ← Real.rpow_neg hybar.le, mul_comm (s ^ _)]
        rw [EventuallyEq.deriv_eq h_eq_t, htd.deriv]
      rw [iteratedDeriv_succ, iteratedDeriv_one, EventuallyEq.deriv_eq hderiv_F, hF'_deriv.deriv,
        hderiv_g, hn_eq_alpha]
      dsimp only [F'', g']
      ring

/-- Helper integral `∫ y in 0..ybar, y * log y = ybar^2 / 2 * log ybar - ybar^2 / 4` for `ybar > 0`. -/
lemma integral_id_mul_log_from_zero {ybar : ℝ} (hybar : 0 < ybar) :
    IntervalIntegrable (fun y : ℝ => y * Real.log y) volume 0 ybar ∧
      ∫ y in (0 : ℝ)..ybar, y * Real.log y = ybar ^ 2 / 2 * Real.log ybar - ybar ^ 2 / 4 := by
  have hint : IntervalIntegrable (fun y : ℝ => y * Real.log y) volume 0 ybar := by
    have hlog := intervalIntegrable_log' (a := 0) (b := ybar)
    simpa [mul_comm] using hlog.continuousOn_mul continuousOn_id
  refine ⟨hint, ?_⟩
  let F : ℝ → ℝ := fun y => y ^ 2 / 2 * Real.log y - y ^ 2 / 4
  have hderiv : ∀ y ∈ Ioo (0 : ℝ) ybar, HasDerivAt F (y * Real.log y) y := by
    intro y hy
    have hlog : HasDerivAt Real.log (y⁻¹) y := Real.hasDerivAt_log hy.1.ne'
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / 2) y y := by
      convert (hasDerivAt_pow 2 y).div_const 2 using 1
      ring
    have hmul := hsq.mul hlog
    have hsub : HasDerivAt (fun t : ℝ => t ^ 2 / 4) (y / 2) y := by
      convert (hasDerivAt_pow 2 y).div_const 4 using 1
      ring
    convert hmul.sub hsub using 1
    have hy_ne : y ≠ 0 := hy.1.ne'
    field_simp
    ring
  have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun y : ℝ => Real.log y * y ^ (2 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_log_mul_rpow_nhdsGT_zero two_pos
    have h1 : Tendsto (fun y : ℝ => y ^ 2 / 2 * Real.log y) (𝓝[>] 0) (𝓝 0) := by
      have heq : ∀ᶠ y in 𝓝[>] (0 : ℝ),
          y ^ 2 / 2 * Real.log y = (1 / 2 : ℝ) * (Real.log y * y ^ (2 : ℝ)) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [Real.rpow_two]
        ring
      refine Tendsto.congr' (heq.mono fun _ hy => hy.symm) ?_
      simpa using ht.const_mul (1 / 2 : ℝ)
    have h2 : Tendsto (fun y : ℝ => y ^ 2 / 4) (𝓝[>] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun y : ℝ => y ^ 2 / 4) 0 := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
    simpa [F] using h1.sub h2
  have hlim_b : Tendsto F (𝓝[<] ybar) (𝓝 (F ybar)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hcont : ContinuousAt F ybar := by
      dsimp only [F]
      exact (((continuousAt_id.pow 2).div_const 2).mul (Real.continuousAt_log hybar.ne')).sub
        ((continuousAt_id.pow 2).div_const 4)
    exact hcont.tendsto
  have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hybar hderiv hint hlim0 hlim_b
  simpa [F] using hev

/-- **Proposition 4(b)**: For every `n ≥ 1` and `ybar > 0`, `h_n` is interval-integrable on `[0, ybar]`
and integrates to `1`. -/
theorem stationary_density_integrates_one (n : ℕ) (hn : 1 ≤ n) {ybar : ℝ} (hybar : 0 < ybar) :
    IntervalIntegrable (stationaryDensity n ybar) volume 0 ybar ∧
      ∫ y in (0 : ℝ)..ybar, stationaryDensity n ybar y = 1 := by
  have hybar_ne : ybar ≠ 0 := hybar.ne'
  by_cases h1 : n = 1
  · subst h1
    let g₁ : ℝ → ℝ := fun y => (1 / ybar) * (Real.sqrt ybar * y ^ (-1 / 2 : ℝ) - 1)
    have hint_rpow : IntervalIntegrable (fun y : ℝ => y ^ (-1 / 2 : ℝ)) volume 0 ybar :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hg_int : IntervalIntegrable g₁ volume 0 ybar :=
      ((hint_rpow.const_mul (Real.sqrt ybar)).sub intervalIntegrable_const).const_mul (1 / ybar)
    have heq : Set.EqOn g₁ (stationaryDensity 1 ybar) (Set.uIoc 0 ybar) := by
      rw [Set.uIoc_of_le hybar.le]
      intro y hy
      dsimp only [g₁]
      unfold stationaryDensity
      simp only [↓reduceIte]
      rw [Real.sqrt_div hybar.le, Real.sqrt_eq_rpow y, div_eq_mul_inv (Real.sqrt ybar) _,
        ← Real.rpow_neg hy.1.le, neg_div]
    have hint : IntervalIntegrable (stationaryDensity 1 ybar) volume 0 ybar := hg_int.congr heq
    refine ⟨hint, ?_⟩
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => (heq hy).symm)]
    dsimp only [g₁]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hint_rpow.const_mul (Real.sqrt ybar)) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      mul_one]
    have hrpow : ∫ y in (0 : ℝ)..ybar, y ^ (-1 / 2 : ℝ) = 2 * Real.sqrt ybar := by
      rw [integral_rpow (Or.inl (by norm_num)),
        show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
      ring
    rw [hrpow]
    have hsqrt_sq : Real.sqrt ybar * (2 * Real.sqrt ybar) = 2 * ybar := by
      calc
        Real.sqrt ybar * (2 * Real.sqrt ybar)
            = 2 * (Real.sqrt ybar * Real.sqrt ybar) := by ring
        _ = 2 * ybar := by rw [Real.mul_self_sqrt hybar.le]
    rw [hsqrt_sq]
    field_simp
    ring
  · by_cases h2 : n = 2
    · subst h2
      let g₂ : ℝ → ℝ := fun y => (1 / ybar) * (Real.log ybar - Real.log y)
      have hint_log : IntervalIntegrable Real.log volume 0 ybar :=
        intervalIntegral.intervalIntegrable_log'
      have hg_int : IntervalIntegrable g₂ volume 0 ybar :=
        (intervalIntegrable_const.sub hint_log).const_mul (1 / ybar)
      have heq : Set.EqOn g₂ (stationaryDensity 2 ybar) (Set.uIoc 0 ybar) := by
        rw [Set.uIoc_of_le hybar.le]
        intro y hy
        dsimp only [g₂]
        unfold stationaryDensity
        simp only [OfNat.ofNat_ne_one, ↓reduceIte]
        rw [Real.log_div hybar_ne hy.1.ne']
      have hint : IntervalIntegrable (stationaryDensity 2 ybar) volume 0 ybar := hg_int.congr heq
      refine ⟨hint, ?_⟩
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => (heq hy).symm)]
      dsimp only [g₂]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const hint_log,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        integral_log_from_zero]
      field_simp
      ring
    · have hn3 : 3 ≤ n := by omega
      let r : ℝ := ((n : ℝ) - 2) / 2
      have hr_pos : 0 < r := by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        dsimp only [r]
        linarith
      let c : ℝ := (n : ℝ) / (((n : ℝ) - 2) * ybar)
      let gₙ : ℝ → ℝ := fun y => c * (1 - (ybar ^ r)⁻¹ * y ^ r)
      have hint_rpow : IntervalIntegrable (fun y : ℝ => y ^ r) volume 0 ybar :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hg_int : IntervalIntegrable gₙ volume 0 ybar :=
        (intervalIntegrable_const.sub (hint_rpow.const_mul (ybar ^ r)⁻¹)).const_mul c
      have heq : Set.EqOn gₙ (stationaryDensity n ybar) (Set.uIoc 0 ybar) := by
        rw [Set.uIoc_of_le hybar.le]
        intro y hy
        dsimp only [gₙ, c, r]
        unfold stationaryDensity
        simp only [h1, h2, ↓reduceIte]
        rw [Real.div_rpow hy.1.le hybar.le, div_eq_inv_mul (y ^ _)]
      have hint : IntervalIntegrable (stationaryDensity n ybar) volume 0 ybar := hg_int.congr heq
      refine ⟨hint, ?_⟩
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => (heq hy).symm)]
      dsimp only [gₙ]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const (hint_rpow.const_mul (ybar ^ r)⁻¹),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        mul_one, integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith), sub_zero]
      have hpow_ne : ybar ^ r ≠ 0 := (Real.rpow_pos_of_pos hybar r).ne'
      have hpow_add : ybar ^ (r + 1) = ybar ^ r * ybar := by
        rw [Real.rpow_add hybar r 1, Real.rpow_one]
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hn3_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have hn2_ne : (n : ℝ) - 2 ≠ 0 := by linarith
      rw [hpow_add]
      dsimp only [c, r]
      field_simp [hpow_ne, hn_ne, hn2_ne, hybar_ne]
      ring

/-- **Proposition 4(c)**: For every `n ≥ 1` and `ybar > 0`, the stationary second moment
(expected squared price gap across firms) equals `E[y] = (n / (2 * (n + 2))) * ybar`. -/
theorem stationary_expected_sq_gap (n : ℕ) (hn : 1 ≤ n) {ybar : ℝ} (hybar : 0 < ybar) :
    IntervalIntegrable (fun y : ℝ => y * stationaryDensity n ybar y) volume 0 ybar ∧
      ∫ y in (0 : ℝ)..ybar, y * stationaryDensity n ybar y =
        ((n : ℝ) / (2 * ((n : ℝ) + 2))) * ybar := by
  have hybar_ne : ybar ≠ 0 := hybar.ne'
  by_cases h1 : n = 1
  · subst h1
    let g₁ : ℝ → ℝ := fun y => (1 / ybar) * (Real.sqrt ybar * y ^ (1 / 2 : ℝ) - y)
    have hint_rpow : IntervalIntegrable (fun y : ℝ => y ^ (1 / 2 : ℝ)) volume 0 ybar :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hint_id : IntervalIntegrable (fun y : ℝ => y) volume 0 ybar :=
      continuous_id.intervalIntegrable 0 ybar
    have hg_int : IntervalIntegrable g₁ volume 0 ybar :=
      ((hint_rpow.const_mul (Real.sqrt ybar)).sub hint_id).const_mul (1 / ybar)
    have heq : Set.EqOn g₁ (fun y : ℝ => y * stationaryDensity 1 ybar y) (Set.uIoc 0 ybar) := by
      rw [Set.uIoc_of_le hybar.le]
      intro y hy
      dsimp only [g₁]
      unfold stationaryDensity
      simp only [↓reduceIte]
      rw [Real.sqrt_div hybar.le, Real.sqrt_eq_rpow y, div_eq_mul_inv (Real.sqrt ybar) _,
        ← Real.rpow_neg hy.1.le, ← neg_div]
      have hy_half : y * y ^ (-1 / 2 : ℝ) = y ^ (1 / 2 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one y]
        rw [← Real.rpow_add hy.1]
        norm_num
      calc
        (1 / ybar) * (Real.sqrt ybar * y ^ (1 / 2 : ℝ) - y)
            = (1 / ybar) * (Real.sqrt ybar * (y * y ^ (-1 / 2 : ℝ)) - y) := by rw [hy_half]
        _ = y * ((1 / ybar) * (Real.sqrt ybar * y ^ (-1 / 2 : ℝ) - 1)) := by ring
    have hint : IntervalIntegrable (fun y : ℝ => y * stationaryDensity 1 ybar y) volume 0 ybar :=
      hg_int.congr heq
    refine ⟨hint, ?_⟩
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => (heq hy).symm)]
    dsimp only [g₁]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hint_rpow.const_mul (Real.sqrt ybar)) hint_id,
      intervalIntegral.integral_const_mul, integral_id,
      integral_rpow (Or.inl (by norm_num)),
      Real.zero_rpow (by norm_num), sub_zero, zero_pow two_ne_zero, sub_zero]
    have hybar_sq : Real.sqrt ybar * ybar ^ ((1 / 2 : ℝ) + 1) = ybar ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hybar,
        show (1 / 2 : ℝ) + ((1 / 2 : ℝ) + 1) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [mul_div_assoc', hybar_sq]
    norm_num
    field_simp
    ring
  · by_cases h2 : n = 2
    · subst h2
      let g₂ : ℝ → ℝ := fun y => (1 / ybar) * (Real.log ybar * y - y * Real.log y)
      have hint_id : IntervalIntegrable (fun y : ℝ => y) volume 0 ybar :=
        continuous_id.intervalIntegrable 0 ybar
      have hint_ylog : IntervalIntegrable (fun y : ℝ => y * Real.log y) volume 0 ybar :=
        intervalIntegral.intervalIntegrable_log'.continuousOn_mul continuousOn_id
      have hg_int : IntervalIntegrable g₂ volume 0 ybar :=
        ((hint_id.const_mul (Real.log ybar)).sub hint_ylog).const_mul (1 / ybar)
      have heq : Set.EqOn g₂ (fun y : ℝ => y * stationaryDensity 2 ybar y) (Set.uIoc 0 ybar) := by
        rw [Set.uIoc_of_le hybar.le]
        intro y hy
        dsimp only [g₂]
        unfold stationaryDensity
        simp only [OfNat.ofNat_ne_one, ↓reduceIte]
        rw [Real.log_div hybar_ne hy.1.ne']
        ring
      have hint : IntervalIntegrable (fun y : ℝ => y * stationaryDensity 2 ybar y) volume 0 ybar :=
        hg_int.congr heq
      refine ⟨hint, ?_⟩
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => (heq hy).symm)]
      dsimp only [g₂]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hint_id.const_mul (Real.log ybar)) hint_ylog,
        intervalIntegral.integral_const_mul, integral_id,
        zero_pow two_ne_zero, sub_zero, (integral_id_mul_log_from_zero hybar).2]
      norm_num
      field_simp
      ring
    · have hn3 : 3 ≤ n := by omega
      let r : ℝ := ((n : ℝ) - 2) / 2
      have hr_pos : 0 < r := by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        dsimp only [r]
        linarith
      let c : ℝ := (n : ℝ) / (((n : ℝ) - 2) * ybar)
      let gₙ : ℝ → ℝ := fun y => c * (y - (ybar ^ r)⁻¹ * y ^ (r + 1))
      have hint_id : IntervalIntegrable (fun y : ℝ => y) volume 0 ybar :=
        continuous_id.intervalIntegrable 0 ybar
      have hint_rpow : IntervalIntegrable (fun y : ℝ => y ^ (r + 1)) volume 0 ybar :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hg_int : IntervalIntegrable gₙ volume 0 ybar :=
        (hint_id.sub (hint_rpow.const_mul (ybar ^ r)⁻¹)).const_mul c
      have heq : Set.EqOn gₙ (fun y : ℝ => y * stationaryDensity n ybar y) (Set.uIoc 0 ybar) := by
        rw [Set.uIoc_of_le hybar.le]
        intro y hy
        dsimp only [gₙ, c, r]
        unfold stationaryDensity
        simp only [h1, h2, ↓reduceIte]
        rw [Real.div_rpow hy.1.le hybar.le]
        have hy_add : y * (y ^ (((n : ℝ) - 2) / 2) / ybar ^ (((n : ℝ) - 2) / 2)) =
            (ybar ^ (((n : ℝ) - 2) / 2))⁻¹ * y ^ (((n : ℝ) - 2) / 2 + 1) := by
          have hy_mul : y * y ^ (((n : ℝ) - 2) / 2) = y ^ (((n : ℝ) - 2) / 2 + 1) := by
            conv_lhs => arg 1; rw [← Real.rpow_one y]
            rw [← Real.rpow_add hy.1, add_comm (1 : ℝ)]
          calc
            y * (y ^ (((n : ℝ) - 2) / 2) / ybar ^ (((n : ℝ) - 2) / 2))
                = (ybar ^ (((n : ℝ) - 2) / 2))⁻¹ * (y * y ^ (((n : ℝ) - 2) / 2)) := by ring
            _ = (ybar ^ (((n : ℝ) - 2) / 2))⁻¹ * y ^ (((n : ℝ) - 2) / 2 + 1) := by rw [hy_mul]
        calc
          ((n : ℝ) / (((n : ℝ) - 2) * ybar)) *
              (y - (ybar ^ (((n : ℝ) - 2) / 2))⁻¹ * y ^ (((n : ℝ) - 2) / 2 + 1))
              = ((n : ℝ) / (((n : ℝ) - 2) * ybar)) *
                  (y - y * (y ^ (((n : ℝ) - 2) / 2) / ybar ^ (((n : ℝ) - 2) / 2))) := by
                rw [hy_add]
          _ = y * (((n : ℝ) / (((n : ℝ) - 2) * ybar)) *
                  (1 - y ^ (((n : ℝ) - 2) / 2) / ybar ^ (((n : ℝ) - 2) / 2))) := by ring
      have hint : IntervalIntegrable (fun y : ℝ => y * stationaryDensity n ybar y) volume 0 ybar :=
        hg_int.congr heq
      refine ⟨hint, ?_⟩
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => (heq hy).symm)]
      dsimp only [gₙ]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hint_id (hint_rpow.const_mul (ybar ^ r)⁻¹),
        intervalIntegral.integral_const_mul, integral_id,
        zero_pow two_ne_zero, sub_zero,
        integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith), sub_zero]
      have hpow_ne : ybar ^ r ≠ 0 := (Real.rpow_pos_of_pos hybar r).ne'
      have hpow_add : ybar ^ (r + 1 + 1) = ybar ^ r * ybar ^ 2 := by
        rw [show r + 1 + 1 = r + ((2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_add hybar, Real.rpow_natCast]
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hn3_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have hn2_ne : (n : ℝ) - 2 ≠ 0 := by linarith
      have hnp2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
      rw [mul_div_assoc', hpow_add]
      dsimp only [c, r]
      field_simp [hpow_ne, hn_ne, hn2_ne, hnp2_ne, hybar_ne]
      ring

end Proposition4

end AlvarezLippiMenuCost
