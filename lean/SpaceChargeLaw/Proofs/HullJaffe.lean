-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpaceChargeLaw.Proofs.BesselPatch
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Theorem 5: Exact 3D Crossed-Field Hull Cutoff and Unconditional 3D Bursian–Jaffé Ceiling

Proves:
- Theorem 5(a) (`eq:thm5a`):
  - Exact kinetic Hull cutoff `b > 1 ⟹ I = 0` identically;
  - Magnetically insulated ceiling `I / I_CL ≤ hullCeiling b` for all `0 ≤ b ≤ 1`;
  - `hullCeiling 0 = 1`, `StrictAntiOn hullCeiling [0, 1]`, and the exact Euler Beta–Gamma
    Hull-threshold limit `hullCeiling 1 = (2 Γ(2/3) √π / Γ(7/6) - 4)⁻¹`.
- Theorem 5(b) (`eq:thm5b-closed`, `eq:thm5b-opt`):
  - Automatic `φ + V₀ ≥ 0` on `closure D.Ω` and pointwise kinetic bound with `√(φ + V₀)`;
  - Exact rational evaluations `fB(27/37) = 0`, `fE(27/37) = 37/64`, `fI(27/37) = 15/37`;
  - Optimized two-sided ceiling `eq:thm5b-opt` via `SplitPlanarGreen`;
  - Universal closed-form ceiling `1369/1440` (`eq:thm5b-closed`) and grounded drift ceiling
    `I ≤ (1369/160) I_CL(V₀)` at `V = 0`.
-/

@[expose] public section

namespace SpaceChargeLaw

open MeasureTheory Filter Topology BigOperators

/-! ### 1. Exact properties and Euler Beta–Gamma value of `hullCeiling` -/

lemma intervalIntegrable_inv_sqrt_one_sub :
    IntervalIntegrable (fun s : ℝ => (1 - s) ^ (-(1 : ℝ) / 2)) volume 0 1 := by
  have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 : ℝ) / 2)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)
  have h2 := h1.comp_sub_left (1 : ℝ)
  simpa using h2.symm

lemma intervalIntegrable_beta_23_12 :
    IntervalIntegrable (fun s : ℝ => s ^ (-(1 : ℝ) / 3) * (1 - s) ^ (-(1 : ℝ) / 2)) volume 0 1 := by
  have hL : IntervalIntegrable (fun s : ℝ => s ^ (-(1 : ℝ) / 3) * (1 - s) ^ (-(1 : ℝ) / 2))
      volume 0 (1 / 2) := by
    have hr : IntervalIntegrable (fun s : ℝ => s ^ (-(1 : ℝ) / 3)) volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 3)
    have hc : ContinuousOn (fun s : ℝ => (1 - s) ^ (-(1 : ℝ) / 2)) (Set.uIcc 0 (1 / 2)) := by
      rw [Set.uIcc_of_le (by norm_num)]
      exact (continuousOn_const.sub continuousOn_id).rpow_const
        (fun s hs => Or.inl (by change 1 - s ≠ 0; linarith [hs.2]))
    exact hr.mul_continuousOn hc
  have hR : IntervalIntegrable (fun s : ℝ => s ^ (-(1 : ℝ) / 3) * (1 - s) ^ (-(1 : ℝ) / 2))
      volume (1 / 2) 1 := by
    have hr : IntervalIntegrable (fun s : ℝ => (1 - s) ^ (-(1 : ℝ) / 2)) volume (1 / 2) 1 :=
      intervalIntegrable_inv_sqrt_one_sub.mono_set (by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]
        exact fun s hs => ⟨by linarith [hs.1], hs.2⟩)
    have hc : ContinuousOn (fun s : ℝ => s ^ (-(1 : ℝ) / 3)) (Set.uIcc (1 / 2) 1) := by
      rw [Set.uIcc_of_le (by norm_num)]
      exact continuousOn_id.rpow_const (fun s hs => Or.inl (by change s ≠ 0; linarith [hs.1]))
    exact hr.continuousOn_mul hc
  exact hL.trans hR

lemma intervalIntegrable_hull_denom {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    IntervalIntegrable (fun s : ℝ => (s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b ^ 2 * s))
      volume 0 1 := by
  have hb2_le : b ^ 2 ≤ 1 := by nlinarith
  have hdom : IntervalIntegrable
      (fun s : ℝ => s ^ (-(1 : ℝ) / 3) * (1 - s) ^ (-(1 : ℝ) / 2)) volume 0 1 :=
    intervalIntegrable_beta_23_12
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ => (s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b ^ 2 * s))
      (volume.restrict (Set.uIoc 0 1)) := by
    have hc : ContinuousOn (fun s : ℝ => (s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b ^ 2 * s))
        (Set.Ioo (0 : ℝ) 1) := by
      refine ((continuousOn_id.rpow_const (fun s (hs : s ∈ Set.Ioo (0 : ℝ) 1) =>
          Or.inl (by change s ≠ 0; exact hs.1.ne'))).sub continuousOn_const).div
        ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).sqrt) ?_
      intro s hs
      have hpos : 0 < 1 - b ^ 2 * s := by nlinarith [hs.1, hs.2]
      exact (Real.sqrt_pos.mpr hpos).ne'
    have h1 : AEStronglyMeasurable
        (fun s : ℝ => (s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b ^ 2 * s))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      hc.aestronglyMeasurable measurableSet_Ioo
    have hEq : volume.restrict (Set.uIoc (0 : ℝ) 1) = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
      rw [Set.uIoc_of_le zero_le_one]
      exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rwa [hEq]
  refine hdom.mono_fun' hmeas ?_
  have hne1 : ∀ᵐ s : ℝ ∂volume, s ≠ 1 := by
    rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne1] with s hs hsn1
  rw [Set.uIoc_of_le zero_le_one] at hs
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 hsn1
  have h1ms : 0 < 1 - s := by linarith
  have h1mb : 1 - s ≤ 1 - b ^ 2 * s := by nlinarith
  have hsq_ge : Real.sqrt (1 - s) ≤ Real.sqrt (1 - b ^ 2 * s) := Real.sqrt_le_sqrt h1mb
  have hs_ge1 : (1 : ℝ) ≤ s ^ (-(1 : ℝ) / 3) := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hs0.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hs0 _)).mpr
      (Real.rpow_le_one hs0.le hs1.le (by norm_num))
  have hnn : 0 ≤ (s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b ^ 2 * s) :=
    div_nonneg (by linarith) (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  calc (s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b ^ 2 * s)
      ≤ s ^ (-(1 : ℝ) / 3) / Real.sqrt (1 - b ^ 2 * s) :=
        div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    _ ≤ s ^ (-(1 : ℝ) / 3) / Real.sqrt (1 - s) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hs0.le _) (Real.sqrt_pos.mpr h1ms) hsq_ge
    _ = s ^ (-(1 : ℝ) / 3) * (1 - s) ^ (-(1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg h1ms.le]
        congr 2; ring

lemma hull_denom_pos {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 < ∫ s in (0 : ℝ)..1, (s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b ^ 2 * s) := by
  have h0 : ∫ s in (0 : ℝ)..1, (s ^ (-(1 : ℝ) / 3) - 1) = 1 / 2 := by
    have h1 := integral_besselPsi_zero_mode (d := 1) zero_lt_one
    simpa [Real.one_rpow] using h1
  have hge : ∫ s in (0 : ℝ)..1, (s ^ (-(1 : ℝ) / 3) - 1) ≤
      ∫ s in (0 : ℝ)..1, (s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b ^ 2 * s) := by
    have hi0 : IntervalIntegrable (fun s : ℝ => s ^ (-(1 : ℝ) / 3) - 1) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 3)).sub
        intervalIntegrable_const
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one hi0
      (intervalIntegrable_hull_denom hb0 hb1) ?_
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs0 : 0 < s := hs.1
    have hs1 : s < 1 := hs.2
    have hb2_le : b ^ 2 ≤ 1 := by nlinarith
    have h1mb_pos : 0 < 1 - b ^ 2 * s := by nlinarith
    have h1mb_le : 1 - b ^ 2 * s ≤ 1 := by nlinarith [sq_nonneg b]
    have hsq_le : Real.sqrt (1 - b ^ 2 * s) ≤ 1 := by
      calc Real.sqrt (1 - b ^ 2 * s) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1mb_le
        _ = 1 := Real.sqrt_one
    have hs_ge1 : (1 : ℝ) ≤ s ^ (-(1 : ℝ) / 3) := by
      rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hs0.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hs0 _)).mpr
        (Real.rpow_le_one hs0.le hs1.le (by norm_num))
    exact le_div_iff₀ (Real.sqrt_pos.mpr h1mb_pos) |>.mpr
      (mul_le_of_le_one_right (by linarith) hsq_le)
  linarith

/-- `hullCeiling 0 = 1`. -/
theorem hullCeiling_zero : hullCeiling 0 = 1 := by
  unfold hullCeiling
  have h1 : (fun s : ℝ => (s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - (0 : ℝ) ^ 2 * s)) =
      fun s => s ^ (-(1 : ℝ) / 3) - 1 := by
    ext s; simp
  rw [h1]
  have h0 : ∫ s in (0 : ℝ)..1, (s ^ (-(1 : ℝ) / 3) - 1) = 1 / 2 := by
    simpa [Real.one_rpow] using integral_besselPsi_zero_mode (d := 1) zero_lt_one
  rw [h0]; norm_num

/-- `hullCeiling` is strictly decreasing on `[0, 1]`. -/
theorem hullCeiling_strictAntiOn : StrictAntiOn hullCeiling (Set.Icc (0 : ℝ) 1) := by
  intro b1 hb1 b2 hb2 hlt
  unfold hullCeiling
  have hden1 : 0 < ∫ s in (0 : ℝ)..1, (s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b1 ^ 2 * s) :=
    hull_denom_pos hb1.1 hb1.2
  have hden_lt :
      (∫ s in (0 : ℝ)..1, (s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b1 ^ 2 * s)) <
      (∫ s in (0 : ℝ)..1, (s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b2 ^ 2 * s)) := by
    have hdiff_pos : 0 < ∫ s in (0 : ℝ)..1,
        ((s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b2 ^ 2 * s) -
         (s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b1 ^ 2 * s)) := by
      have hi1 := intervalIntegrable_hull_denom hb1.1 hb1.2
      have hi2 := intervalIntegrable_hull_denom hb2.1 hb2.2
      have hdiff := hi2.sub hi1
      -- Split at `1/4` and `3/4`: nonnegative on `[0,1]`, strictly positive on `[1/4, 3/4]`!
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (a := (0 : ℝ)) (b := (1 / 4 : ℝ)) (c := (3 / 4 : ℝ))
        (hdiff.mono_set (by rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]; intro s hs; exact ⟨hs.1, by linarith [hs.2]⟩))
        (hdiff.mono_set (by rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]; intro s hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩))
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (a := (0 : ℝ)) (b := (3 / 4 : ℝ)) (c := (1 : ℝ))
        (hdiff.mono_set (by rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]; intro s hs; exact ⟨hs.1, by linarith [hs.2]⟩))
        (hdiff.mono_set (by rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]; intro s hs; exact ⟨by linarith [hs.1], hs.2⟩))
      have hpt_nn : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          0 ≤ (s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b2 ^ 2 * s) -
              (s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b1 ^ 2 * s) := by
        intro s hs
        have hb2_le : b2 ^ 2 ≤ 1 := by nlinarith [hb2.1, hb2.2]
        have hb2_gt : b1 ^ 2 < b2 ^ 2 := by nlinarith [hb1.1]
        have h1 : 0 < 1 - b2 ^ 2 * s := by nlinarith [hs.1, hs.2]
        have h2 : 1 - b2 ^ 2 * s < 1 - b1 ^ 2 * s := by nlinarith [hs.1]
        have hsq : Real.sqrt (1 - b2 ^ 2 * s) ≤ Real.sqrt (1 - b1 ^ 2 * s) := Real.sqrt_le_sqrt h2.le
        have hnum : 0 ≤ s ^ (-(1 : ℝ) / 3) - 1 := by
          have : (1 : ℝ) ≤ s ^ (-(1 : ℝ) / 3) := by
            rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hs.1.le]
            exact (one_le_inv₀ (Real.rpow_pos_of_pos hs.1 _)).mpr
              (Real.rpow_le_one hs.1.le hs.2.le (by norm_num))
          linarith
        have := div_le_div_of_nonneg_left hnum (Real.sqrt_pos.mpr h1) hsq
        linarith
      have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..(1 / 4),
          ((s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b2 ^ 2 * s) -
           (s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b1 ^ 2 * s)) := by
        refine intervalIntegral.integral_nonneg_of_ae_restrict (by norm_num) ?_
        rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hpt_nn s ⟨hs.1, by linarith [hs.2]⟩
      have hnn3 : 0 ≤ ∫ s in (3 / 4 : ℝ)..1,
          ((s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b2 ^ 2 * s) -
           (s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b1 ^ 2 * s)) := by
        refine intervalIntegral.integral_nonneg_of_ae_restrict (by norm_num) ?_
        rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hpt_nn s ⟨by linarith [hs.1], hs.2⟩
      have hmid_pos : 0 < ∫ s in (1 / 4 : ℝ)..(3 / 4),
          ((s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b2 ^ 2 * s) -
           (s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b1 ^ 2 * s)) := by
        have hb1_le : b1 ^ 2 ≤ 1 := by nlinarith [hb1.1, hb1.2]
        have hb2_le : b2 ^ 2 ≤ 1 := by nlinarith [hb2.1, hb2.2]
        have hcont : ContinuousOn (fun s : ℝ =>
            (s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b2 ^ 2 * s) -
            (s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b1 ^ 2 * s)) (Set.Icc (1 / 4) (3 / 4)) := by
          refine ContinuousOn.sub ?_ ?_
          · exact ((continuousOn_id.rpow_const fun s (hs : s ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) =>
                Or.inl (by change s ≠ 0; linarith [hs.1])).sub continuousOn_const).div
              ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).sqrt)
              (fun s hs => (Real.sqrt_pos.mpr (by nlinarith [hs.1, hs.2])).ne')
          · exact ((continuousOn_id.rpow_const fun s (hs : s ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) =>
                Or.inl (by change s ≠ 0; linarith [hs.1])).sub continuousOn_const).div
              ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).sqrt)
              (fun s hs => (Real.sqrt_pos.mpr (by nlinarith [hs.1, hs.2])).ne')
        refine intervalIntegral.integral_pos (by norm_num) hcont
          (fun s hs => hpt_nn s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        have hb2_gt : b1 ^ 2 < b2 ^ 2 := by nlinarith [hb1.1]
        have h1 : 0 < 1 - b2 ^ 2 * (1 / 2 : ℝ) := by nlinarith
        have h2 : 1 - b2 ^ 2 * (1 / 2 : ℝ) < 1 - b1 ^ 2 * (1 / 2 : ℝ) := by nlinarith
        have hsq : Real.sqrt (1 - b2 ^ 2 * (1 / 2 : ℝ)) < Real.sqrt (1 - b1 ^ 2 * (1 / 2 : ℝ)) :=
          Real.sqrt_lt_sqrt h1.le h2
        have hnum_pos : 0 < (1 / 2 : ℝ) ^ (-(1 : ℝ) / 3) - 1 := by
          have : (1 : ℝ) < (1 / 2 : ℝ) ^ (-(1 : ℝ) / 3) := by
            rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg (by norm_num)]
            exact (one_lt_inv₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr
              (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))
          linarith
        have hlt_div := div_lt_div_of_pos_left hnum_pos (Real.sqrt_pos.mpr h1) hsq
        linarith
      linarith [hsplit1, hsplit2]
    rw [intervalIntegral.integral_sub (intervalIntegrable_hull_denom hb2.1 hb2.2)
      (intervalIntegrable_hull_denom hb1.1 hb1.2)] at hdiff_pos
    linarith
  exact div_lt_div_of_pos_left (by norm_num) hden1 hden_lt

/-- Exact Euler Beta–Gamma value at the Hull threshold `b = 1`:
`hullCeiling 1 = (2 Γ(2/3) √π / Γ(7/6) - 4)⁻¹`. -/
theorem hullCeiling_one_eq_gamma :
    hullCeiling 1 =
      (2 * Real.Gamma ((2 : ℝ) / 3) * Real.sqrt Real.pi / Real.Gamma ((7 : ℝ) / 6) - 4)⁻¹ := by
  -- Evaluate `∫_0^1 s^(-1/3) (1 - s)^(-1/2) ds = Γ(2/3) √π / Γ(7/6)` via `Complex.betaIntegral_eq_Gamma_mul_div`
  have hbeta_real :
      (∫ s in (0 : ℝ)..1, s ^ (-(1 : ℝ) / 3) * (1 - s) ^ (-(1 : ℝ) / 2)) =
      Real.Gamma ((2 : ℝ) / 3) * Real.sqrt Real.pi / Real.Gamma ((7 : ℝ) / 6) := by
    have hcb := Complex.betaIntegral_eq_Gamma_mul_div ((2 : ℝ) / 3 : ℂ) ((1 : ℝ) / 2 : ℂ)
      (by norm_num) (by norm_num)
    have hlhs : Complex.betaIntegral ((2 : ℝ) / 3 : ℂ) ((1 : ℝ) / 2 : ℂ) =
        ((∫ s in (0 : ℝ)..1, s ^ (-(1 : ℝ) / 3) * (1 - s) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
      unfold Complex.betaIntegral
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr_ae ?_
      have hne0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by rw [ae_iff]; simp
      have hne1 : ∀ᵐ s : ℝ ∂volume, s ≠ 1 := by rw [ae_iff]; simp
      filter_upwards [hne0, hne1] with s hs0 hs1 hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem
      have hs_pos : 0 < s := lt_of_le_of_ne hmem.1.le (Ne.symm hs0)
      have h1ms_pos : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hmem.2 hs1)
      have he1 : ((2 : ℝ) / 3 : ℂ) - 1 = ((-(1 : ℝ) / 3 : ℝ) : ℂ) := by push_cast; ring
      have he2 : ((1 : ℝ) / 2 : ℂ) - 1 = ((-(1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [he1, he2, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow hs_pos.le, ← Complex.ofReal_cpow h1ms_pos.le, ← Complex.ofReal_mul]
    have hrhs : Complex.Gamma ((2 : ℝ) / 3 : ℂ) * Complex.Gamma ((1 : ℝ) / 2 : ℂ) /
        Complex.Gamma (((2 : ℝ) / 3 : ℂ) + ((1 : ℝ) / 2 : ℂ)) =
        ((Real.Gamma ((2 : ℝ) / 3) * Real.sqrt Real.pi / Real.Gamma ((7 : ℝ) / 6) : ℝ) : ℂ) := by
      have hadd : ((2 : ℝ) / 3 : ℂ) + ((1 : ℝ) / 2 : ℂ) = (((7 : ℝ) / 6 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hadd,
        show ((2 : ℝ) / 3 : ℂ) = (((2 : ℝ) / 3 : ℝ) : ℂ) by push_cast; rfl,
        show ((1 : ℝ) / 2 : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
        Real.Gamma_one_half_eq]
      push_cast; rfl
    rw [hlhs, hrhs] at hcb
    exact Complex.ofReal_injective hcb
  have hsub_int : ∫ s in (0 : ℝ)..1, (1 - s) ^ (-(1 : ℝ) / 2) = 2 := by
    have h1 := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-(1 : ℝ) / 2)) (1 : ℝ)
      (a := 0) (b := 1)
    rw [sub_zero, sub_self] at h1
    rw [h1, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2))]
    norm_num
  have hden1 : ∫ s in (0 : ℝ)..1, (s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - (1 : ℝ) ^ 2 * s) =
      Real.Gamma ((2 : ℝ) / 3) * Real.sqrt Real.pi / Real.Gamma ((7 : ℝ) / 6) - 2 := by
    have hcongr : ∫ s in (0 : ℝ)..1, (s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - (1 : ℝ) ^ 2 * s) =
        ∫ s in (0 : ℝ)..1, (s ^ (-(1 : ℝ) / 3) * (1 - s) ^ (-(1 : ℝ) / 2) - (1 - s) ^ (-(1 : ℝ) / 2)) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne1 : ∀ᵐ s : ℝ ∂volume, s ≠ 1 := by rw [ae_iff]; simp
      filter_upwards [hne1] with s hsn1 hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem
      have h1ms : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hmem.2 hsn1)
      rw [one_pow, one_mul, Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg h1ms.le]
      rw [show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring]
      ring
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_beta_23_12 intervalIntegrable_inv_sqrt_one_sub,
      hbeta_real, hsub_int]
  unfold hullCeiling
  rw [hden1]
  have h2 : 2 * (Real.Gamma ((2 : ℝ) / 3) * Real.sqrt Real.pi / Real.Gamma ((7 : ℝ) / 6) - 2) =
      2 * Real.Gamma ((2 : ℝ) / 3) * Real.sqrt Real.pi / Real.Gamma ((7 : ℝ) / 6) - 4 := by ring
  rw [← h2, div_eq_mul_inv, mul_inv]
  norm_num

/-! ### 2. Theorem 5(a): Exact 3D Crossed-Field Hull Cutoff & Insulated Ceiling -/

/-- Theorem 5(a), Part 1 (Exact Kinetic Hull Cutoff): for `B₀ > B_H` (`b > 1`),
every collisionless crossed-field flow with canonical momentum `p_y = 0` on `supp(f)` has
`I = 0` identically. -/
theorem thm_5a_hull_cutoff (D : DiodeDomain) (P : PhysicalParams)
    (H : VacuumPotential D P.ε₀) (G : PlanarGeometry D H) (F : ColdKineticFlow D P)
    (B₀ : ℝ) (_hB₀ : 0 ≤ B₀) (hb_gt : 1 < B₀ / hullB P.e P.m P.V G.d)
    (hcanon : ∀ x ∈ D.Ω, ∀ᵐ v ∂(F.f x),
      (1 / 2 : ℝ) * P.m * ((v 0) ^ 2 + (v 2) ^ 2) +
        (1 / 2 : ℝ) * P.m * ((P.e * B₀ / P.m) * x 2) ^ 2 ≤ P.e * F.φ x) :
    F.I = 0 := by
  have hBH_pos : 0 < hullB P.e P.m P.V G.d := by
    unfold hullB; have := P.he; have := P.hm; have := P.hV; have := G.hd; positivity
  set b : ℝ := B₀ / hullB P.e P.m P.V G.d
  have hpot := lem_1_nonrel_potential_bounds D P H F
  -- On `{x ∈ D.Ω | G.d / b^2 < x 2}`, `(1/2) m (ω_c x_2)^2 > e φ(x)`, so `f x = 0` and `J x = 0`!
  have hJ_zero_near : ∀ x ∈ D.Ω, G.d / b ^ 2 < x 2 → F.J x = 0 := by
    intro x hx hxz
    have hx2_pos : 0 < x 2 := lt_trans (div_pos G.hd (sq_pos_of_pos (by linarith))) hxz
    have hφ_le : F.φ x ≤ P.V * (x 2 / G.d) := by
      have h := (hpot x (subset_closure hx)).2
      rwa [G.h_eq_z x (subset_closure hx)] at h
    have hmag_eq : (1 / 2 : ℝ) * P.m * ((P.e * B₀ / P.m) * x 2) ^ 2 =
        P.e * P.V * b ^ 2 * (x 2 / G.d) ^ 2 := by
      have hB0_eq : B₀ = b * hullB P.e P.m P.V G.d := (div_eq_iff hBH_pos.ne').mp rfl
      rw [hB0_eq]
      unfold hullB
      have hsq : (Real.sqrt (2 * P.m * P.V / P.e)) ^ 2 = 2 * P.m * P.V / P.e :=
        Real.sq_sqrt (by have := P.hm; have := P.hV; have := P.he; positivity)
      have hm_ne : P.m ≠ 0 := P.hm.ne'
      have he_ne : P.e ≠ 0 := P.he.ne'
      have hd_ne : G.d ≠ 0 := G.hd.ne'
      calc (1 / 2 : ℝ) * P.m * ((P.e * (b * (1 / G.d * Real.sqrt (2 * P.m * P.V / P.e))) / P.m) * x 2) ^ 2
          = (1 / 2 : ℝ) * P.m * (P.e ^ 2 * b ^ 2 * (x 2) ^ 2 / (P.m ^ 2 * G.d ^ 2)) *
              (Real.sqrt (2 * P.m * P.V / P.e)) ^ 2 := by ring
        _ = (1 / 2 : ℝ) * P.m * (P.e ^ 2 * b ^ 2 * (x 2) ^ 2 / (P.m ^ 2 * G.d ^ 2)) *
              (2 * P.m * P.V / P.e) := by rw [hsq]
        _ = P.e * P.V * b ^ 2 * (x 2 / G.d) ^ 2 := by field_simp
    have hstrict : P.e * F.φ x < (1 / 2 : ℝ) * P.m * ((P.e * B₀ / P.m) * x 2) ^ 2 := by
      rw [hmag_eq]
      have h1 : 1 < b ^ 2 * (x 2 / G.d) := by
        have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos (by linarith)
        have : G.d < b ^ 2 * x 2 := by
          have := (div_lt_iff₀ hb2_pos).mp hxz; linarith
        rw [← mul_div_assoc]
        exact (one_lt_div G.hd).mpr (by linarith)
      have h2 : P.e * P.V * (x 2 / G.d) < P.e * P.V * b ^ 2 * (x 2 / G.d) ^ 2 := by
        have hpos : 0 < P.e * P.V * (x 2 / G.d) := by
          have := P.he; have := P.hV; have := G.hd; positivity
        nlinarith
      have h3 : P.e * F.φ x ≤ P.e * P.V * (x 2 / G.d) := by
        have := P.he; nlinarith
      linarith
    have hf0 : F.f x = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      have hfalse : ∀ᵐ v ∂(F.f x), False := by
        filter_upwards [hcanon x hx] with v hv
        have hke : 0 ≤ (1 / 2 : ℝ) * P.m * ((v 0) ^ 2 + (v 2) ^ 2) := by
          have := P.hm; positivity
        linarith
      have : F.f x {v | ¬False} = 0 := by simpa [ae_iff] using hfalse
      simpa using this
    rw [F.J_eq x hx, hf0, integral_zero_measure, smul_zero]
  -- By continuity of `F.J` on `closure D.Ω`, `F.J x = 0` on `D.Γ₁` (where `x 2 = G.d > G.d / b^2`)!
  have hJ_Γ₁ : ∀ x ∈ D.Γ₁, F.J x = 0 := by
    intro x hx
    have hx_cl : x ∈ closure D.Ω := D.Γ₁_sub hx
    have hx2 : x 2 = G.d := by
      have h1 := H.h_Γ₁ x hx
      rw [G.h_eq_z x hx_cl, div_eq_one_iff_eq G.hd.ne'] at h1
      exact h1
    have hlt_d : G.d / b ^ 2 < x 2 := by
      rw [hx2]
      have hb2_gt : 1 < b ^ 2 := by nlinarith
      exact div_lt_self G.hd hb2_gt
    have hU_nhds : {y : Point3 | G.d / b ^ 2 < y 2} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (EuclideanSpace.proj 2).continuous).mem_nhds hlt_d
    have hlim : Tendsto F.J (𝓝[D.Ω] x) (𝓝 (F.J x)) :=
      (F.contOn_J x hx_cl).mono_left (nhdsWithin_mono x subset_closure)
    have hne : NeBot (𝓝[D.Ω] x) := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
    have hev : ∀ᶠ y in 𝓝[D.Ω] x, F.J y = 0 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hU_nhds] with y hy hyz
      exact hJ_zero_near y hy hyz
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  rw [F.I_eq]
  have hzero : ∀ x ∈ D.Γ₁, inner ℝ (F.J x) (D.ν x) = 0 := fun x hx => by
    rw [hJ_Γ₁ x hx, inner_zero_left]
  rw [setIntegral_congr_fun D.measurableSet_Γ₁ hzero]
  simp

/-- Theorem 5(a), Part 2 (Magnetically Insulated Ceiling `eq:thm5a`): for `0 ≤ b ≤ 1`,
`I / I_CL ≤ hullCeiling b`. -/
theorem thm_5a_hull_insulated (D : DiodeDomain) (P : PhysicalParams)
    (H : VacuumPotential D P.ε₀) (G : PlanarGeometry D H) (C : CoareaSlicing D H)
    (F : ColdKineticFlow D P) (B₀ : ℝ) (hB₀ : 0 ≤ B₀)
    (hb_le : B₀ / hullB P.e P.m P.V G.d ≤ 1)
    (hcanon : ∀ x ∈ D.Ω, ∀ᵐ v ∂(F.f x),
      (1 / 2 : ℝ) * P.m * ((v 0) ^ 2 + (v 2) ^ 2) +
        (1 / 2 : ℝ) * P.m * ((P.e * B₀ / P.m) * x 2) ^ 2 ≤ P.e * F.φ x) :
    F.I / I_CL P.ε₀ P.e P.m P.V G.d G.A ≤ hullCeiling (B₀ / hullB P.e P.m P.V G.d) := by
  have hBH_pos : 0 < hullB P.e P.m P.V G.d := by
    unfold hullB; have := P.he; have := P.hm; have := P.hV; have := G.hd; positivity
  set b : ℝ := B₀ / hullB P.e P.m P.V G.d
  have hb0 : 0 ≤ b := div_nonneg hB₀ hBH_pos.le
  have hpot := lem_1_nonrel_potential_bounds D P H F
  -- Step 1: Pointwise bound `|J_2 x| / √(1 - b^2 h x) ≤ ε₀ √(2e/m) √(φ x) Δφ x`
  have hJ2_bd : ∀ x ∈ D.Ω,
      |F.J x 2| / Real.sqrt (1 - b ^ 2 * H.h x) ≤
        P.ε₀ * Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * laplacian3 F.φ x := by
    intro x hx
    have hh_pos : 0 < H.h x := H.h_pos x hx
    have hh_lt : H.h x < 1 := H.h_lt_one x hx
    have hb2_le : b ^ 2 ≤ 1 := by nlinarith
    have h1mb_pos : 0 < 1 - b ^ 2 * H.h x := by nlinarith
    have hφ_nn : 0 ≤ F.φ x := (hpot x (subset_closure hx)).1
    have hφ_le : F.φ x ≤ P.V * H.h x := (hpot x (subset_closure hx)).2
    have hv2_bd : ∀ᵐ v ∂(F.f x), |v 2| ≤
        Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * Real.sqrt (1 - b ^ 2 * H.h x) := by
      filter_upwards [hcanon x hx] with v hv
      have hmag_eq : (1 / 2 : ℝ) * P.m * ((P.e * B₀ / P.m) * x 2) ^ 2 =
          P.e * P.V * b ^ 2 * (H.h x) ^ 2 := by
        have hB0_eq : B₀ = b * hullB P.e P.m P.V G.d := (div_eq_iff hBH_pos.ne').mp rfl
        rw [hB0_eq, G.h_eq_z x (subset_closure hx)]
        unfold hullB
        have hsq : (Real.sqrt (2 * P.m * P.V / P.e)) ^ 2 = 2 * P.m * P.V / P.e :=
          Real.sq_sqrt (by have := P.hm; have := P.hV; have := P.he; positivity)
        have hm_ne : P.m ≠ 0 := P.hm.ne'
        have he_ne : P.e ≠ 0 := P.he.ne'
        have hd_ne : G.d ≠ 0 := G.hd.ne'
        calc (1 / 2 : ℝ) * P.m * ((P.e * (b * (1 / G.d * Real.sqrt (2 * P.m * P.V / P.e))) / P.m) * x 2) ^ 2
            = (1 / 2 : ℝ) * P.m * (P.e ^ 2 * b ^ 2 * (x 2) ^ 2 / (P.m ^ 2 * G.d ^ 2)) *
                (Real.sqrt (2 * P.m * P.V / P.e)) ^ 2 := by ring
          _ = (1 / 2 : ℝ) * P.m * (P.e ^ 2 * b ^ 2 * (x 2) ^ 2 / (P.m ^ 2 * G.d ^ 2)) *
                (2 * P.m * P.V / P.e) := by rw [hsq]
          _ = P.e * P.V * b ^ 2 * (x 2 / G.d) ^ 2 := by field_simp
      rw [hmag_eq] at hv
      have hsq_le : (v 2) ^ 2 ≤ (2 * P.e / P.m) * F.φ x * (1 - b ^ 2 * H.h x) := by
        have hV_ge : P.e * F.φ x * b ^ 2 * H.h x ≤ P.e * P.V * b ^ 2 * (H.h x) ^ 2 := by
          have : 0 ≤ P.e * b ^ 2 * H.h x := by have := P.he; positivity
          nlinarith
        have h1 : (1 / 2 : ℝ) * P.m * (v 2) ^ 2 ≤ P.e * F.φ x * (1 - b ^ 2 * H.h x) := by
          have : 0 ≤ (1 / 2 : ℝ) * P.m * (v 0) ^ 2 := by have := P.hm; positivity
          nlinarith
        have hm_pos := P.hm
        rw [show (2 * P.e / P.m) * F.φ x * (1 - b ^ 2 * H.h x) =
            (2 * (P.e * F.φ x * (1 - b ^ 2 * H.h x))) / P.m by ring, le_div_iff₀ hm_pos]
        nlinarith
      have hrhs_nn : 0 ≤ Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * Real.sqrt (1 - b ^ 2 * H.h x) := by
        positivity
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt ((v 2) ^ 2)
          ≤ Real.sqrt ((2 * P.e / P.m) * F.φ x * (1 - b ^ 2 * H.h x)) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * Real.sqrt (1 - b ^ 2 * H.h x) := by
            rw [Real.sqrt_mul (by have := P.he; have := P.hm; positivity),
              Real.sqrt_mul (by have := P.he; have := P.hm; positivity)]
    -- Integrate `|v 2|` over `F.f x`
    have hJ2_eq : F.J x 2 = P.e * ∫ v, v 2 ∂(F.f x) := by
      have h1 := congrArg (fun u : Point3 => u 2) (F.J_eq x hx)
      simp only [PiLp.smul_apply, smul_eq_mul] at h1
      rw [h1]
      congr 1
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).integral_comp_comm (F.int_v x hx)).symm
    have hInt_v2 : Integrable (fun v : Point3 => v 2) (F.f x) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).integrable_comp (F.int_v x hx)
    have hbd_int : |F.J x 2| ≤
        P.e * (F.f x Set.univ).toReal *
          (Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * Real.sqrt (1 - b ^ 2 * H.h x)) := by
      have := F.finite_f x hx
      rw [hJ2_eq, abs_mul, abs_of_pos P.he, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ P.he.le
      calc |∫ v, v 2 ∂(F.f x)|
          ≤ ∫ v, |v 2| ∂(F.f x) := abs_integral_le_integral_abs
        _ ≤ ∫ _v, (Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * Real.sqrt (1 - b ^ 2 * H.h x)) ∂(F.f x) := by
            refine integral_mono_ae hInt_v2.abs (integrable_const _) hv2_bd
        _ = (F.f x Set.univ).toReal *
              (Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * Real.sqrt (1 - b ^ 2 * H.h x)) := by
            rw [integral_const, smul_eq_mul, Measure.real_def]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr h1mb_pos), F.gauss_law x hx, F.n_eq x hx]
    have hε₀_ne : P.ε₀ ≠ 0 := P.hε₀.ne'
    have hsimp : P.ε₀ * Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) *
        (P.e / P.ε₀ * (F.f x Set.univ).toReal) * Real.sqrt (1 - b ^ 2 * H.h x) =
        P.e * (F.f x Set.univ).toReal *
          (Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * Real.sqrt (1 - b ^ 2 * H.h x)) := by
      field_simp
    linarith
  -- Step 2: Apply `prop_1_master_half` and planar coarea slicing!
  have hlap_nonneg : ∀ x ∈ D.Ω, 0 ≤ laplacian3 F.φ x := fun x hx => by
    rw [F.gauss_law x hx, F.n_eq x hx]
    exact mul_nonneg (div_nonneg P.he.le P.hε₀.le) ENNReal.toReal_nonneg
  have ⟨hInt1, _, hmaster⟩ := prop_1_master_half D P.hε₀ P.hV H
    F.contOn_φ F.contDiff_φ F.contOn_grad_φ
    (fun x hx => (hpot x hx).1) hlap_nonneg F.φ_Γ₀ (fun x hx => (F.φ_Γ₁ x hx).le) F.φ_ΓN
    F.grad_φ_Γ₀_nonpos F.int_grad_φ_Γ₀ F.int_lap_φ F.int_grad_sq_φ
  have hmaster1 : ∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * Real.sqrt (F.φ x) * laplacian3 F.φ x ≤
      (2 / 9 : ℝ) * P.V ^ ((3 : ℝ) / 2) * (G.A / G.d) := by
    have hdef_nn : 0 ≤ (8 / 9 : ℝ) * ∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (H.h x) ^ 2 *
        ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / H.h y) x‖ ^ 2 := by
      refine mul_nonneg (by norm_num) (setIntegral_nonneg D.isOpen_Ω.measurableSet fun x hx => ?_)
      have : (1 : ℝ) ≤ (H.h x) ^ (-(1 : ℝ) / 3) := by
        rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg (H.h_pos x hx).le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos (H.h_pos x hx) _)).mpr
          (Real.rpow_le_one (H.h_pos x hx).le (H.h_lt_one x hx).le (by norm_num))
      have : 0 ≤ (H.h x) ^ (-(1 : ℝ) / 3) - 1 := by linarith
      positivity
    rw [G.Cvac_planar] at hmaster
    have hε₀_ne : P.ε₀ ≠ 0 := P.hε₀.ne'
    have hsimp : P.ε₀ * G.A / G.d / P.ε₀ = G.A / G.d := by field_simp
    rw [hsimp] at hmaster
    linarith
  have hgrad_h : ∀ x ∈ D.Ω, grad3 H.h x = (1 / G.d) • e3 2 := by
    intro x hx
    have heq : H.h =ᶠ[𝓝 x] fun y => y 2 / G.d := by
      filter_upwards [D.isOpen_Ω.mem_nhds hx] with y hy
      exact G.h_eq_z y (subset_closure hy)
    ext i
    rw [grad3_apply, partial3_congr_nhds i heq]
    have hfd : HasFDerivAt (fun y : Point3 => y 2 / G.d)
        ((1 / G.d) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) x := by
      simpa [div_eq_mul_inv, mul_comm] using
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := x)).const_mul (1 / G.d)
    rw [partial3, hfd.fderiv]
    simp [PiLp.smul_apply, e3, EuclideanSpace.proj, eq_comm]
  have hnorm_h : ∀ x ∈ D.Ω, ‖grad3 H.h x‖ = 1 / G.d := fun x hx => by
    rw [hgrad_h x hx, norm_smul, Real.norm_of_nonneg (by have := G.hd; positivity), norm_e3, mul_one]
  -- Slicing: `∫_Ω ((h^(-1/3) - 1) / √(1 - b^2 h)) |J_2| ≥ F.I * d * ∫_0^1 (s^(-1/3) - 1)/√(1 - b^2 s)`
  let g_bulk : Point3 → ℝ := fun x =>
    ((H.h x) ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b ^ 2 * H.h x) * |F.J x 2|
  have hInt_g : IntegrableOn g_bulk D.Ω volume := by
    have hb2_le : b ^ 2 ≤ 1 := by nlinarith
    have hmeas : AEStronglyMeasurable g_bulk (volume.restrict D.Ω) := by
      have hc : ContinuousOn g_bulk D.Ω := by
        refine ((((H.contOn_h.mono subset_closure).rpow_const
          (fun x hx => Or.inl (H.h_pos x hx).ne')).sub continuousOn_const).div
          ((continuousOn_const.sub (continuousOn_const.mul (H.contOn_h.mono subset_closure))).sqrt)
          (fun x hx => (Real.sqrt_pos.mpr (by
            change 0 < 1 - b ^ 2 * H.h x
            nlinarith [H.h_pos x hx, H.h_lt_one x hx])).ne')).mul
          (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn
            (F.contOn_J.mono subset_closure)).abs)
      exact hc.aestronglyMeasurable D.isOpen_Ω.measurableSet
    refine (hInt1.const_mul (P.ε₀ * Real.sqrt (2 * P.e / P.m))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet] with x hx
    have hw_nn : 0 ≤ (H.h x) ^ (-(1 : ℝ) / 3) - 1 := by
      have : (1 : ℝ) ≤ (H.h x) ^ (-(1 : ℝ) / 3) := by
        rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg (H.h_pos x hx).le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos (H.h_pos x hx) _)).mpr
          (Real.rpow_le_one (H.h_pos x hx).le (H.h_lt_one x hx).le (by norm_num))
      linarith
    have hg_nn : 0 ≤ g_bulk x := by dsimp only [g_bulk]; positivity
    rw [Real.norm_of_nonneg hg_nn]
    dsimp only [g_bulk]
    rw [div_mul_eq_mul_div, mul_div_assoc]
    calc ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (|F.J x 2| / Real.sqrt (1 - b ^ 2 * H.h x))
        ≤ ((H.h x) ^ (-(1 : ℝ) / 3) - 1) *
            (P.ε₀ * Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * laplacian3 F.φ x) :=
          mul_le_mul_of_nonneg_left (hJ2_bd x hx) hw_nn
      _ = P.ε₀ * Real.sqrt (2 * P.e / P.m) *
            (((H.h x) ^ (-(1 : ℝ) / 3) - 1) * Real.sqrt (F.φ x) * laplacian3 F.φ x) := by ring
  have hcoarea_int : IntegrableOn (fun x => (G.d * g_bulk x) * ‖grad3 H.h x‖) D.Ω volume := by
    refine hInt_g.congr_fun (fun x hx => ?_) D.isOpen_Ω.measurableSet
    rw [hnorm_h x hx]; field_simp [G.hd.ne']
  have hcoarea := C.coarea_eq (fun x => G.d * g_bulk x) hcoarea_int
  have hslice_int := C.coarea_integrable_slice (fun x => G.d * g_bulk x) hcoarea_int
  have hbulk_eq : ∫ x in D.Ω, g_bulk x = ∫ t in (0 : ℝ)..1, ∫ x, G.d * g_bulk x ∂(C.muSlice t) := by
    rw [← hcoarea]
    refine setIntegral_congr_fun D.isOpen_Ω.measurableSet fun x hx => ?_
    rw [hnorm_h x hx]; field_simp [G.hd.ne']
  have hflux_ae := lem_1_equipotential_flux_general D H C F.J F.I F.contDiff_J F.contOn_J F.div_J F.J_ΓN
    F.int_J_Γ₁ F.I_eq
  have hJ2_slice_int : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      Integrable (fun x => F.J x 2) (C.muSlice t) := by
    have hInt_J2 : IntegrableOn (fun x => F.J x 2 * ‖grad3 H.h x‖) D.Ω volume := by
      have hc : ContinuousOn (fun x => F.J x 2 * ‖grad3 H.h x‖) (closure D.Ω) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn F.contOn_J).mul
          H.contOn_grad_h.norm
      exact (hc.integrableOn_compact D.isCompact_closure_Ω).mono_set subset_closure
    exact (C.coarea_integrable_slice (fun x => F.J x 2) hInt_J2).1
  have hslice_lb :
      G.d * F.I * (∫ t in (0 : ℝ)..1, (t ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b ^ 2 * t)) ≤
      ∫ x in D.Ω, g_bulk x := by
    rw [hbulk_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one
      ((intervalIntegrable_hull_denom hb0 hb_le).const_mul (G.d * F.I)) hslice_int.2 ?_
    have hEq_res : volume.restrict (Set.Icc (0 : ℝ) 1) = volume.restrict (Set.Ioo (0 : ℝ) 1) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
    rw [hEq_res]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hflux_ae, hslice_int.1, hJ2_slice_int]
      with t ht hflux hint_t hJ2_int
    have hwt_nn : 0 ≤ (t ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b ^ 2 * t) := by
      have : (1 : ℝ) ≤ t ^ (-(1 : ℝ) / 3) := by
        rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg ht.1.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos ht.1 _)).mpr
          (Real.rpow_le_one ht.1.le ht.2.le (by norm_num))
      exact div_nonneg (by linarith) (Real.sqrt_nonneg _)
    -- On `Σ_t`, `inner (F.J x) ((1 / ‖grad3 H.h x‖) • grad3 H.h x) = F.J x 2 ≤ |F.J x 2|`!
    have hinner_le : F.I ≤ ∫ x, |F.J x 2| ∂(C.muSlice t) := by
      rw [hflux.1]
      have hcongr_J2 : ∫ x, inner ℝ (F.J x) ((1 / ‖grad3 H.h x‖) • grad3 H.h x) ∂(C.muSlice t) =
          ∫ x, F.J x 2 ∂(C.muSlice t) := by
        refine integral_congr_ae ?_
        filter_upwards [C.supported_slice t ht] with x ⟨hxΩ, _⟩
        rw [hnorm_h x hxΩ, hgrad_h x hxΩ, smul_smul, one_div_mul_cancel (by have := G.hd; positivity), one_smul]
        rw [real_inner_comm]
        have hdot : inner ℝ (e3 2) (F.J x) = F.J x 2 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          rw [Fin.sum_univ_three]
          simp [e3]
        exact hdot
      rw [hcongr_J2]
      exact integral_mono_ae hJ2_int hJ2_int.abs (Eventually.of_forall fun x => le_abs_self (F.J x 2))
    have hconst_out : ∫ x, G.d * g_bulk x ∂(C.muSlice t) =
        G.d * ((t ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b ^ 2 * t)) *
          ∫ x, |F.J x 2| ∂(C.muSlice t) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [C.supported_slice t ht] with x ⟨_, hhx⟩
      dsimp only [g_bulk]; rw [hhx]; ring
    rw [hconst_out]
    have hmul := mul_le_mul_of_nonneg_left hinner_le (mul_nonneg G.hd.le hwt_nn)
    linarith
  have hbulk_ub : ∫ x in D.Ω, g_bulk x ≤
      (2 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) * P.V ^ ((3 : ℝ) / 2) * (G.A / G.d) := by
    have h1 : ∫ x in D.Ω, g_bulk x ≤
        P.ε₀ * Real.sqrt (2 * P.e / P.m) *
          ∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * Real.sqrt (F.φ x) * laplacian3 F.φ x := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hInt_g (hInt1.const_mul _) D.isOpen_Ω.measurableSet fun x hx => ?_
      have hw_nn : 0 ≤ (H.h x) ^ (-(1 : ℝ) / 3) - 1 := by
        have : (1 : ℝ) ≤ (H.h x) ^ (-(1 : ℝ) / 3) := by
          rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg (H.h_pos x hx).le]
          exact (one_le_inv₀ (Real.rpow_pos_of_pos (H.h_pos x hx) _)).mpr
            (Real.rpow_le_one (H.h_pos x hx).le (H.h_lt_one x hx).le (by norm_num))
        linarith
      dsimp only [g_bulk]
      rw [div_mul_eq_mul_div, mul_div_assoc]
      calc ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (|F.J x 2| / Real.sqrt (1 - b ^ 2 * H.h x))
          ≤ ((H.h x) ^ (-(1 : ℝ) / 3) - 1) *
              (P.ε₀ * Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * laplacian3 F.φ x) :=
            mul_le_mul_of_nonneg_left (hJ2_bd x hx) hw_nn
        _ = P.ε₀ * Real.sqrt (2 * P.e / P.m) *
              (((H.h x) ^ (-(1 : ℝ) / 3) - 1) * Real.sqrt (F.φ x) * laplacian3 F.φ x) := by ring
    have hconst_pos : 0 < P.ε₀ * Real.sqrt (2 * P.e / P.m) := by
      have := P.hε₀; have := P.he; have := P.hm; positivity
    have h2 := mul_le_mul_of_nonneg_left hmaster1 hconst_pos.le
    linarith
  -- Combine `hslice_lb` and `hbulk_ub` into `F.I / I_CL ≤ hullCeiling b`!
  have hden_pos := hull_denom_pos hb0 hb_le
  have hICL_pos : 0 < I_CL P.ε₀ P.e P.m P.V G.d G.A := by
    unfold I_CL J_CL; have := P.hε₀; have := P.he; have := P.hm; have := P.hV; have := G.hA; have := G.hd; positivity
  unfold hullCeiling
  rw [div_le_div_iff₀ hICL_pos hden_pos]
  unfold I_CL J_CL
  have hcomb : G.d * (F.I * (∫ t in (0 : ℝ)..1, (t ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b ^ 2 * t))) ≤
      (2 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) * P.V ^ ((3 : ℝ) / 2) * (G.A / G.d) := by
    have := le_trans hslice_lb hbulk_ub
    linarith
  have hdiv := (le_div_iff₀' G.hd).mpr hcomb
  have hsimp : (2 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) * P.V ^ ((3 : ℝ) / 2) * (G.A / G.d) / G.d =
      (1 / 2 : ℝ) * ((4 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) * (P.V ^ ((3 : ℝ) / 2) / G.d ^ 2) * G.A) := by
    have hd_ne : G.d ≠ 0 := G.hd.ne'; field_simp; ring
  linarith

/-! ### 3. Theorem 5(b): Unconditional 3D Planar Bursian–Jaffé Injected-Beam Ceiling -/

/-- Theorem 5(b), Step 1: for any injected-beam kinetic flow (`V₀ > 0`, `V ≥ 0`),
`φ + V₀ ≥ 0` everywhere on `closure D.Ω`. -/
theorem thm_5b_potential_nonneg (D : DiodeDomain) {ε₀ e m V V₀ : ℝ}
    (F : InjectedKineticFlow D ε₀ e m V V₀) :
    ∀ x ∈ closure D.Ω, 0 ≤ F.φ x + V₀ := by
  let u : Point3 → ℝ := fun x => -(F.φ x + V₀)
  have hu_le0 : ∀ x ∈ closure D.Ω, u x ≤ 0 := D.weak_max_principle u
    (F.contOn_φ.add continuousOn_const).neg
    (F.contDiff_φ.add contDiffOn_const).neg
    (fun x hx hux => by
      have hneg : F.φ x + V₀ < 0 := by dsimp only [u] at hux; linarith
      have hf0 : F.f x = 0 := by
        rw [← Measure.measure_univ_eq_zero]
        have hfalse : ∀ᵐ v ∂(F.f x), False := by
          filter_upwards [F.energy_cap x hx] with v hv
          have hke : 0 ≤ (1 / 2 : ℝ) * m * ‖v‖ ^ 2 := by have := F.hm; positivity
          have he : e * (F.φ x + V₀) < 0 := mul_neg_of_pos_of_neg F.he hneg
          linarith
        have : F.f x {v | ¬False} = 0 := by simpa [ae_iff] using hfalse
        simpa using this
      have hlap_φ : laplacian3 F.φ x = 0 := by
        rw [F.gauss_law x hx, F.n_eq x hx, hf0]; simp
      have hlap_u : laplacian3 u x = -laplacian3 F.φ x := by
        show laplacian3 (fun y => -(F.φ y + V₀)) x = -laplacian3 F.φ x
        rw [laplacian3_neg, laplacian3_add_const D.isOpen_Ω V₀ F.contDiff_φ hx]
      rw [hlap_u, hlap_φ, neg_zero])
    (fun x hx => by
      dsimp only [u]; rw [F.φ_Γ₀ x hx, zero_add]; linarith [F.hV₀])
    (fun x hx => by
      dsimp only [u]; rw [F.φ_Γ₁ x hx]; linarith [F.hV, F.hV₀])
    (fun x hx => by
      have hfd : ∀ y ∈ D.Ω, grad3 u y = -(grad3 F.φ y) := fun y hy => by
        have hd := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) F.contDiff_φ hy
        show grad3 (fun z => -(F.φ z + V₀)) y = -(grad3 F.φ y)
        rw [grad3_neg, grad3_add_const F.φ V₀ hd]
      have hlim : Tendsto (fun y => inner ℝ (-(grad3 F.φ y)) (D.ν x)) (𝓝[D.Ω] x)
          (𝓝 (inner ℝ (-(grad3 F.φ x)) (D.ν x))) :=
        (((F.contOn_grad_φ x (D.ΓN_sub hx)).neg).inner continuousWithinAt_const).mono_left
          (nhdsWithin_mono x subset_closure)
      rw [inner_neg_left, F.φ_ΓN x hx, neg_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [hfd y hy])
  intro x hx
  have := hu_le0 x hx
  dsimp only [u] at this
  linarith

/-- Pointwise kinetic current bound for injected-beam flow:
`‖J(x)‖ ≤ ε₀ √(2e/m) √(φ(x) + V₀) Δφ(x)`. -/
theorem thm_5b_J_bound (D : DiodeDomain) {ε₀ e m V V₀ : ℝ}
    (F : InjectedKineticFlow D ε₀ e m V V₀) :
    ∀ x ∈ D.Ω,
      ‖F.J x‖ ≤ ε₀ * Real.sqrt (2 * e / m) * Real.sqrt (F.φ x + V₀) * laplacian3 F.φ x := by
  have hnn := thm_5b_potential_nonneg D F
  intro x hx
  have hφ_nn : 0 ≤ F.φ x + V₀ := hnn x (subset_closure hx)
  have hv_bd : ∀ᵐ v ∂(F.f x), ‖v‖ ≤ Real.sqrt (2 * e / m) * Real.sqrt (F.φ x + V₀) := by
    filter_upwards [F.energy_cap x hx] with v hv
    have hsq : ‖v‖ ^ 2 ≤ (2 * e / m) * (F.φ x + V₀) := by
      have hm_pos := F.hm
      rw [show (2 * e / m) * (F.φ x + V₀) = (2 * (e * (F.φ x + V₀))) / m by ring, le_div_iff₀ hm_pos]
      nlinarith
    rw [← Real.sqrt_sq (norm_nonneg v)]
    calc Real.sqrt (‖v‖ ^ 2)
        ≤ Real.sqrt ((2 * e / m) * (F.φ x + V₀)) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (2 * e / m) * Real.sqrt (F.φ x + V₀) :=
          Real.sqrt_mul (by have := F.he; have := F.hm; positivity) _
  rw [F.J_eq x hx, norm_smul, Real.norm_of_nonneg F.he.le, F.gauss_law x hx, F.n_eq x hx]
  have h1 : ‖∫ v, v ∂(F.f x)‖ ≤
      (F.f x Set.univ).toReal * (Real.sqrt (2 * e / m) * Real.sqrt (F.φ x + V₀)) := by
    have := F.finite_f x hx
    calc ‖∫ v, v ∂(F.f x)‖
        ≤ ∫ v, ‖v‖ ∂(F.f x) := norm_integral_le_integral_norm _
      _ ≤ ∫ _v, (Real.sqrt (2 * e / m) * Real.sqrt (F.φ x + V₀)) ∂(F.f x) :=
          integral_mono_ae (F.int_v x hx).norm (integrable_const _) hv_bd
      _ = (F.f x Set.univ).toReal * (Real.sqrt (2 * e / m) * Real.sqrt (F.φ x + V₀)) := by
          rw [integral_const, smul_eq_mul, Measure.real_def]
  have hmul := mul_le_mul_of_nonneg_left h1 F.he.le
  have hε₀_ne : ε₀ ≠ 0 := F.hε₀.ne'
  have hsimp : ε₀ * Real.sqrt (2 * e / m) * Real.sqrt (F.φ x + V₀) *
      (e / ε₀ * (F.f x Set.univ).toReal) =
      e * ((F.f x Set.univ).toReal * (Real.sqrt (2 * e / m) * Real.sqrt (F.φ x + V₀))) := by
    field_simp
  linarith

/-! Exact rational evaluations at `r = 27 / 37`: `fB(27/37) = 0`, `fE(27/37) = 37/64`, `fI(27/37) = 15/37`. -/

private lemma rpow_27_37_identities :
    let r : ℝ := 27 / 37
    let t : ℝ := r ^ ((1 : ℝ) / 3)
    0 < t ∧
    t ^ 3 = 27 / 37 ∧
    (1 + r) ^ ((1 : ℝ) / 3) = (4 / 3 : ℝ) * t ∧
    r ^ (-(1 : ℝ) / 3) = t⁻¹ ∧
    (1 + r) ^ (-(1 : ℝ) / 3) = (3 / 4 : ℝ) * t⁻¹ ∧
    r ^ (-(4 : ℝ) / 3) = (37 / 27 : ℝ) * t⁻¹ ∧
    (1 + r) ^ (-(4 : ℝ) / 3) = (111 / 256 : ℝ) * t⁻¹ ∧
    r ^ ((2 : ℝ) / 3) = t ^ 2 ∧
    (1 + r) ^ ((2 : ℝ) / 3) = (16 / 9 : ℝ) * t ^ 2 := by
  intro r t
  have hr : 0 < r := by dsimp only [r]; norm_num
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hr _
  have ht3 : t ^ 3 = 27 / 37 := by
    dsimp only [t, r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h1r_eq : 1 + r = (4 / 3 : ℝ) ^ 3 * r := by dsimp only [r]; norm_num
  have h1r_13 : (1 + r) ^ ((1 : ℝ) / 3) = (4 / 3 : ℝ) * t := by
    rw [h1r_eq, Real.mul_rpow (by norm_num) hr.le]
    have h43 : ((4 / 3 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 4 / 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h43]
  have hr_m13 : r ^ (-(1 : ℝ) / 3) = t⁻¹ := by
    dsimp only [t]
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hr.le]
  have h1r_m13 : (1 + r) ^ (-(1 : ℝ) / 3) = (3 / 4 : ℝ) * t⁻¹ := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg (by linarith), h1r_13]
    field_simp [ht_pos.ne']
  have hr_m43 : r ^ (-(4 : ℝ) / 3) = (37 / 27 : ℝ) * t⁻¹ := by
    rw [show -(4 : ℝ) / 3 = -(1 : ℝ) + (-(1 : ℝ) / 3) by norm_num,
      Real.rpow_add hr, Real.rpow_neg_one, hr_m13]
    dsimp only [r]; norm_num
  have h1r_m43 : (1 + r) ^ (-(4 : ℝ) / 3) = (111 / 256 : ℝ) * t⁻¹ := by
    rw [show -(4 : ℝ) / 3 = -(1 : ℝ) + (-(1 : ℝ) / 3) by norm_num,
      Real.rpow_add (by linarith), Real.rpow_neg_one, h1r_m13]
    dsimp only [r]; norm_num; ring
  have hr_23 : r ^ ((2 : ℝ) / 3) = t ^ 2 := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
  have h1r_23 : (1 + r) ^ ((2 : ℝ) / 3) = (16 / 9 : ℝ) * t ^ 2 := by
    rw [show (2 : ℝ) / 3 = (1 : ℝ) / 3 * (2 : ℕ) by norm_num,
      Real.rpow_mul (by linarith), Real.rpow_natCast, h1r_13]; ring
  exact ⟨ht_pos, ht3, h1r_13, hr_m13, h1r_m13, hr_m43, h1r_m43, hr_23, h1r_23⟩

theorem fB_27_37 : fB (27 / 37 : ℝ) = 0 := by
  have ⟨ht_pos, _, _, hr_m13, h1r_m13, hr_m43, _, _, _⟩ := rpow_27_37_identities
  unfold fB
  rw [hr_m43, h1r_m13, hr_m13]
  have ht_ne : ((27 / 37 : ℝ) ^ ((1 : ℝ) / 3)) ≠ 0 := ht_pos.ne'
  field_simp; ring

theorem fE_27_37 : fE (27 / 37 : ℝ) = 37 / 64 := by
  have ⟨ht_pos, _, _, hr_m13, h1r_m13, _, h1r_m43, _, _⟩ := rpow_27_37_identities
  unfold fE
  rw [h1r_m43, h1r_m13, hr_m13]
  have ht_ne : ((27 / 37 : ℝ) ^ ((1 : ℝ) / 3)) ≠ 0 := ht_pos.ne'
  field_simp; ring

theorem fI_27_37 : fI (27 / 37 : ℝ) = 15 / 37 := by
  have ⟨ht_pos, ht3, _, hr_m13, h1r_m13, _, _, hr_23, h1r_23⟩ := rpow_27_37_identities
  unfold fI
  rw [h1r_23, hr_23, h1r_m13, hr_m13]
  set t : ℝ := (27 / 37 : ℝ) ^ ((1 : ℝ) / 3)
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have h1 : (3 / 2 : ℝ) * ((16 / 9 : ℝ) * t ^ 2 - t ^ 2) - (3 / 4 : ℝ) * t⁻¹ =
      ((7 / 6 : ℝ) * t ^ 3 - 3 / 4) * t⁻¹ := by field_simp; ring
  rw [h1, ht3]
  field_simp; ring

lemma fI_pos {r : ℝ} (hr : 0 < r) : 0 < fI r := by
  have hden : 0 < r ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3) := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hr.le,
      Real.rpow_neg (by linarith)]
    have hlt : r ^ ((1 : ℝ) / 3) < (1 + r) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow hr.le (by linarith) (by norm_num)
    have h1 := inv_strictAnti₀ (Real.rpow_pos_of_pos hr _) hlt
    linarith
  -- Notice the numerator equals `∫_r^{1+r} (u^(-1/3) - (1+r)^(-1/3)) du > 0`!
  have hnum : (3 / 2 : ℝ) * ((1 + r) ^ ((2 : ℝ) / 3) - r ^ ((2 : ℝ) / 3)) - (1 + r) ^ (-(1 : ℝ) / 3) =
      ∫ u in r..(1 + r), (u ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3)) := by
    have hcont : ContinuousOn (fun u : ℝ => u ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3))
        (Set.Icc r (1 + r)) :=
      (continuousOn_id.rpow_const fun u (hu : u ∈ Set.Icc r (1 + r)) =>
        Or.inl (by change u ≠ 0; exact (lt_of_lt_of_le hr hu.1).ne')).sub continuousOn_const
    have hd : ∀ u ∈ Set.Icc r (1 + r),
        HasDerivAt (fun s : ℝ => (3 / 2 : ℝ) * s ^ ((2 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3) * s)
          (u ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3)) u := by
      intro u hu
      have h1 := (Real.hasDerivAt_rpow_const (p := (2 : ℝ) / 3) (Or.inl (lt_of_lt_of_le hr hu.1).ne')).const_mul (3 / 2 : ℝ)
      rw [show (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 by norm_num] at h1
      have h2 := (hasDerivAt_id u).const_mul ((1 + r) ^ (-(1 : ℝ) / 3))
      have hsub := h1.sub h2
      have halg : (3 / 2 : ℝ) * ((2 / 3 : ℝ) * u ^ (-(1 : ℝ) / 3)) - (1 + r) ^ (-(1 : ℝ) / 3) * 1 =
          u ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3) := by ring
      rwa [halg] at hsub
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hd u (by rwa [Set.uIcc_of_le (by linarith)] at hu))
      (hcont.intervalIntegrable_of_Icc (by linarith))
    rw [hftc]; ring
  have hnum_pos : 0 < ∫ u in r..(1 + r), (u ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3)) := by
    have hcont : ContinuousOn (fun u : ℝ => u ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3))
        (Set.Icc r (1 + r)) :=
      (continuousOn_id.rpow_const fun u (hu : u ∈ Set.Icc r (1 + r)) =>
        Or.inl (by change u ≠ 0; exact (lt_of_lt_of_le hr hu.1).ne')).sub continuousOn_const
    refine intervalIntegral.integral_pos (by linarith) hcont (fun u hu => ?_)
      ⟨r, ⟨le_rfl, by linarith⟩, hden⟩
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg (lt_of_lt_of_le hr hu.1.le).le,
      Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 + r)]
    have hle : u ^ ((1 : ℝ) / 3) ≤ (1 + r) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (lt_of_lt_of_le hr hu.1.le).le hu.2 (by norm_num)
    have := inv_anti₀ (Real.rpow_pos_of_pos (lt_of_lt_of_le hr hu.1.le) _) hle
    linarith
  unfold fI
  rw [hnum]
  exact div_pos hnum_pos hden

/-- Scaling identities connecting the dimensional half-slab weight parameters `(lam, δ)`
to the dimensionless functions `fE`, `fB`, and `fI`. -/
private lemma thm_5b_scale_identities (L r : ℝ) (hL : 0 < L) (hr : 0 < r) :
    let dl := r * L
    let lm := (dl ^ (-(1 : ℝ) / 3) - (L + dl) ^ (-(1 : ℝ) / 3))⁻¹
    (lm / 3) * (L + dl) ^ (-(4 : ℝ) / 3) = fE r / L ∧
    -(lm / 3) * dl ^ (-(4 : ℝ) / 3) + (4 / 3 : ℝ) * dl⁻¹ = fB r / L ∧
    ∫ z in (0 : ℝ)..L, lm * ((z + dl) ^ (-(1 : ℝ) / 3) - (L + dl) ^ (-(1 : ℝ) / 3)) = fI r * L := by
  intro dl lm
  have hdl : 0 < dl := mul_pos hr hL
  have hLdl : L + dl = (1 + r) * L := by dsimp only [dl]; ring
  have hp_m13 : ∀ a > 0, (a * L) ^ (-(1 : ℝ) / 3) = a ^ (-(1 : ℝ) / 3) * L ^ (-(1 : ℝ) / 3) :=
    fun a ha => Real.mul_rpow ha.le hL.le
  have hp_m43 : ∀ a > 0, (a * L) ^ (-(4 : ℝ) / 3) = a ^ (-(4 : ℝ) / 3) * L ^ (-(4 : ℝ) / 3) :=
    fun a ha => Real.mul_rpow ha.le hL.le
  have hp_23 : ∀ a > 0, (a * L) ^ ((2 : ℝ) / 3) = a ^ ((2 : ℝ) / 3) * L ^ ((2 : ℝ) / 3) :=
    fun a ha => Real.mul_rpow ha.le hL.le
  have hden_r : 0 < r ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3) := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hr.le,
      Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 + r)]
    have hlt : r ^ ((1 : ℝ) / 3) < (1 + r) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow hr.le (by linarith) (by norm_num)
    have := inv_strictAnti₀ (Real.rpow_pos_of_pos hr _) hlt
    linarith
  have hlm_eq : lm = L ^ ((1 : ℝ) / 3) / (r ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3)) := by
    dsimp only [lm]; rw [hLdl, hp_m13 r hr, hp_m13 (1 + r) (by linarith)]
    have hfac : r ^ (-(1 : ℝ) / 3) * L ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3) * L ^ (-(1 : ℝ) / 3) =
        (r ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3)) * L ^ (-(1 : ℝ) / 3) := by ring
    rw [hfac, mul_inv, show (L ^ (-(1 : ℝ) / 3))⁻¹ = L ^ ((1 : ℝ) / 3) by
      rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hL.le, inv_inv]]
    ring
  have hL_comb1 : L ^ ((1 : ℝ) / 3) * L ^ (-(4 : ℝ) / 3) = L⁻¹ := by
    rw [← Real.rpow_add hL, show (1 : ℝ) / 3 + -(4 : ℝ) / 3 = -1 by norm_num, Real.rpow_neg_one]
  have hL_comb2 : L ^ ((1 : ℝ) / 3) * L ^ ((2 : ℝ) / 3) = L := by
    rw [← Real.rpow_add hL, show (1 : ℝ) / 3 + (2 : ℝ) / 3 = 1 by norm_num, Real.rpow_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hlm_eq, hLdl, hp_m43 (1 + r) (by linarith)]
    unfold fE
    calc L ^ ((1 : ℝ) / 3) / (r ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3)) / 3 *
          ((1 + r) ^ (-(4 : ℝ) / 3) * L ^ (-(4 : ℝ) / 3))
        = ((1 / 3 : ℝ) * (1 + r) ^ (-(4 : ℝ) / 3) / (r ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3))) *
            (L ^ ((1 : ℝ) / 3) * L ^ (-(4 : ℝ) / 3)) := by ring
      _ = ((1 / 3 : ℝ) * (1 + r) ^ (-(4 : ℝ) / 3) / (r ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3))) / L := by
          rw [hL_comb1]; ring
  · rw [hlm_eq, hp_m43 r hr]
    unfold fB
    have hdl_inv : dl⁻¹ = r⁻¹ * L⁻¹ := by dsimp only [dl]; rw [mul_inv]
    rw [hdl_inv]
    have h1 : -(L ^ ((1 : ℝ) / 3) / (r ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3)) / 3) *
          (r ^ (-(4 : ℝ) / 3) * L ^ (-(4 : ℝ) / 3)) =
        -((1 / 3 : ℝ) * r ^ (-(4 : ℝ) / 3) / (r ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3))) *
          (L ^ ((1 : ℝ) / 3) * L ^ (-(4 : ℝ) / 3)) := by ring
    rw [h1, hL_comb1]
    have hr43 : r⁻¹ * r ^ (-(1 : ℝ) / 3) = r ^ (-(4 : ℝ) / 3) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr]; congr 1; norm_num
    have hden_ne : r ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3) ≠ 0 := hden_r.ne'
    have hL_ne : L ≠ 0 := hL.ne'
    have hr_ne : r ≠ 0 := hr.ne'
    have hnum : -(1 / 3 : ℝ) * r ^ (-(4 : ℝ) / 3) +
        (4 / 3 : ℝ) * r⁻¹ * (r ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3)) =
        r ^ (-(4 : ℝ) / 3) - (4 / 3 : ℝ) * r⁻¹ * (1 + r) ^ (-(1 : ℝ) / 3) := by
      have : (4 / 3 : ℝ) * r⁻¹ * r ^ (-(1 : ℝ) / 3) = (4 / 3 : ℝ) * r ^ (-(4 : ℝ) / 3) := by
        rw [mul_assoc, hr43]
      linarith
    rw [← hnum]
    have h1' : (-(1 / 3 : ℝ) * r ^ (-(4 : ℝ) / 3) +
        (4 / 3 : ℝ) * r⁻¹ * (r ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3))) /
        (r ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3)) =
        -(1 / 3 : ℝ) * r ^ (-(4 : ℝ) / 3) / (r ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3)) +
        (4 / 3 : ℝ) * r⁻¹ := by
      rw [add_div, mul_div_cancel_right₀ _ hden_ne]
    rw [h1', div_eq_mul_inv]; ring
  · rw [intervalIntegral.integral_const_mul]
    have hcont : ContinuousOn (fun z : ℝ => (z + dl) ^ (-(1 : ℝ) / 3) - (L + dl) ^ (-(1 : ℝ) / 3))
        (Set.Icc 0 L) :=
      ((continuousOn_id.add continuousOn_const).rpow_const fun z (hz : z ∈ Set.Icc (0 : ℝ) L) =>
        Or.inl (by change z + dl ≠ 0; linarith [hz.1])).sub continuousOn_const
    have hftc : ∫ z in (0 : ℝ)..L, ((z + dl) ^ (-(1 : ℝ) / 3) - (L + dl) ^ (-(1 : ℝ) / 3)) =
        (3 / 2 : ℝ) * ((L + dl) ^ ((2 : ℝ) / 3) - dl ^ ((2 : ℝ) / 3)) - L * (L + dl) ^ (-(1 : ℝ) / 3) := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun z : ℝ => (3 / 2 : ℝ) * (z + dl) ^ ((2 : ℝ) / 3) - (L + dl) ^ (-(1 : ℝ) / 3) * z)
        (fun z hz => by
          rw [Set.uIcc_of_le hL.le] at hz
          have hadd : HasDerivAt (fun s : ℝ => s + dl) 1 z := by simpa using (hasDerivAt_id z).add_const dl
          have hp := ((Real.hasDerivAt_rpow_const (p := (2 : ℝ) / 3) (Or.inl (by linarith [hz.1] : z + dl ≠ 0))).comp z hadd).const_mul (3 / 2 : ℝ)
          rw [show (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 by norm_num] at hp
          have hlin := (hasDerivAt_id z).const_mul ((L + dl) ^ (-(1 : ℝ) / 3))
          have hsub := hp.sub hlin
          have halg : (3 / 2 : ℝ) * ((2 / 3 : ℝ) * (z + dl) ^ (-(1 : ℝ) / 3) * 1) - (L + dl) ^ (-(1 : ℝ) / 3) * 1 =
              (z + dl) ^ (-(1 : ℝ) / 3) - (L + dl) ^ (-(1 : ℝ) / 3) := by ring
          rwa [halg] at hsub)
        (hcont.intervalIntegrable_of_Icc hL.le)
      rw [h1]; simp only [zero_add, mul_zero, sub_zero]; ring
    rw [hftc, hlm_eq, hLdl, hp_23 (1 + r) (by linarith), hp_23 r hr, hp_m13 (1 + r) (by linarith)]
    have hL_1m13 : L * L ^ (-(1 : ℝ) / 3) = L ^ ((2 : ℝ) / 3) := by
      conv_lhs => arg 1; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL]; congr 1; norm_num
    unfold fI
    calc L ^ ((1 : ℝ) / 3) / (r ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3)) *
          ((3 / 2 : ℝ) * ((1 + r) ^ ((2 : ℝ) / 3) * L ^ ((2 : ℝ) / 3) - r ^ ((2 : ℝ) / 3) * L ^ ((2 : ℝ) / 3)) -
            L * ((1 + r) ^ (-(1 : ℝ) / 3) * L ^ (-(1 : ℝ) / 3)))
        = ((3 / 2 : ℝ) * ((1 + r) ^ ((2 : ℝ) / 3) - r ^ ((2 : ℝ) / 3)) - (1 + r) ^ (-(1 : ℝ) / 3)) /
            (r ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3)) *
            (L ^ ((1 : ℝ) / 3) * L ^ ((2 : ℝ) / 3)) := by
          have : L * ((1 + r) ^ (-(1 : ℝ) / 3) * L ^ (-(1 : ℝ) / 3)) =
              (1 + r) ^ (-(1 : ℝ) / 3) * (L * L ^ (-(1 : ℝ) / 3)) := by ring
          rw [this, hL_1m13]; ring
      _ = ((3 / 2 : ℝ) * ((1 + r) ^ ((2 : ℝ) / 3) - r ^ ((2 : ℝ) / 3)) - (1 + r) ^ (-(1 : ℝ) / 3)) /
            (r ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3)) * L := by rw [hL_comb2]

/-- Continuity and nonnegativity of the spliced two-sided Sturm–Picone weight `W` on `closure D.Ω`. -/
private lemma thm_5b_spliced_weight_props (D : DiodeDomain) {ε₀ : ℝ}
    (H : VacuumPotential D ε₀) (G : PlanarGeometry D H)
    {zStar rL rR : ℝ} (hzL : 0 < zStar) (hzR : 0 < G.d - zStar)
    (hrL : 0 < rL) (hrR : 0 < rR) :
    let δL : ℝ := rL * zStar
    let δR : ℝ := rR * (G.d - zStar)
    let lamL : ℝ := (δL ^ (-(1 : ℝ) / 3) - (zStar + δL) ^ (-(1 : ℝ) / 3))⁻¹
    let lamR : ℝ := (δR ^ (-(1 : ℝ) / 3) - (G.d - zStar + δR) ^ (-(1 : ℝ) / 3))⁻¹
    let W : Point3 → ℝ := fun x =>
      if x 2 ≤ zStar
      then lamL * ((zStar - x 2 + δL) ^ (-(1 : ℝ) / 3) - (zStar + δL) ^ (-(1 : ℝ) / 3))
      else lamR * ((x 2 - zStar + δR) ^ (-(1 : ℝ) / 3) - (G.d - zStar + δR) ^ (-(1 : ℝ) / 3))
    (∀ x ∈ closure D.Ω, 0 ≤ W x) ∧ ContinuousOn W (closure D.Ω) := by
  intro δL δR lamL lamR W
  have hδL : 0 < δL := mul_pos hrL hzL
  have hδR : 0 < δR := mul_pos hrR hzR
  have hdenL : 0 < δL ^ (-(1 : ℝ) / 3) - (zStar + δL) ^ (-(1 : ℝ) / 3) := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hδL.le,
      Real.rpow_neg (by linarith : (0 : ℝ) ≤ zStar + δL)]
    have hlt : δL ^ ((1 : ℝ) / 3) < (zStar + δL) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow hδL.le (by linarith) (by norm_num)
    have := inv_strictAnti₀ (Real.rpow_pos_of_pos hδL _) hlt
    linarith
  have hdenR : 0 < δR ^ (-(1 : ℝ) / 3) - (G.d - zStar + δR) ^ (-(1 : ℝ) / 3) := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hδR.le,
      Real.rpow_neg (by linarith : (0 : ℝ) ≤ G.d - zStar + δR)]
    have hlt : δR ^ ((1 : ℝ) / 3) < (G.d - zStar + δR) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow hδR.le (by linarith) (by norm_num)
    have := inv_strictAnti₀ (Real.rpow_pos_of_pos hδR _) hlt
    linarith
  have hlamL : 0 < lamL := inv_pos.mpr hdenL
  have hlamR : 0 < lamR := inv_pos.mpr hdenR
  let WL : Point3 → ℝ := fun x => lamL * ((zStar - x 2 + δL) ^ (-(1 : ℝ) / 3) - (zStar + δL) ^ (-(1 : ℝ) / 3))
  let WR : Point3 → ℝ := fun x => lamR * ((x 2 - zStar + δR) ^ (-(1 : ℝ) / 3) - (G.d - zStar + δR) ^ (-(1 : ℝ) / 3))
  have hx2_bounds : ∀ x ∈ closure D.Ω, 0 ≤ x 2 ∧ x 2 ≤ G.d := by
    intro x hx
    have hh_nn : 0 ≤ H.h x := by
      have hlim : Tendsto H.h (𝓝[D.Ω] x) (𝓝 (H.h x)) :=
        (H.contOn_h x hx).mono_left (nhdsWithin_mono x subset_closure)
      have : NeBot (𝓝[D.Ω] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
      exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun y hy => (H.h_pos y hy).le)
    have hh_le : H.h x ≤ 1 := by
      have hlim : Tendsto H.h (𝓝[D.Ω] x) (𝓝 (H.h x)) :=
        (H.contOn_h x hx).mono_left (nhdsWithin_mono x subset_closure)
      have : NeBot (𝓝[D.Ω] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
      exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun y hy => (H.h_lt_one y hy).le)
    rw [G.h_eq_z x hx] at hh_nn hh_le
    exact ⟨(div_nonneg_iff.mp hh_nn).elim (fun h => h.1) (fun h => by linarith [G.hd]),
      (div_le_one G.hd).mp hh_le⟩
  refine ⟨?_, ?_⟩
  · intro x hx
    dsimp only [W]
    split_ifs with hle
    · have hη_le : zStar - x 2 + δL ≤ zStar + δL := by linarith [(hx2_bounds x hx).1]
      have hη_pos : 0 < zStar - x 2 + δL := by linarith
      refine mul_nonneg hlamL.le ?_
      rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hη_pos.le,
        Real.rpow_neg (by linarith : (0 : ℝ) ≤ zStar + δL)]
      have hle_p : (zStar - x 2 + δL) ^ ((1 : ℝ) / 3) ≤ (zStar + δL) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow hη_pos.le hη_le (by norm_num)
      have := inv_anti₀ (Real.rpow_pos_of_pos hη_pos _) hle_p
      linarith
    · push Not at hle
      have hη_le : x 2 - zStar + δR ≤ G.d - zStar + δR := by linarith [(hx2_bounds x hx).2]
      have hη_pos : 0 < x 2 - zStar + δR := by linarith
      refine mul_nonneg hlamR.le ?_
      rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hη_pos.le,
        Real.rpow_neg (by linarith : (0 : ℝ) ≤ G.d - zStar + δR)]
      have hle_p : (x 2 - zStar + δR) ^ ((1 : ℝ) / 3) ≤ (G.d - zStar + δR) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow hη_pos.le hη_le (by norm_num)
      have := inv_anti₀ (Real.rpow_pos_of_pos hη_pos _) hle_p
      linarith
  · have hWL_open : ContinuousOn WL {y : Point3 | y 2 < zStar + δL} :=
      continuousOn_const.mul (((((continuousOn_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousOn).add
        continuousOn_const).rpow_const (fun y (hy : y ∈ {y : Point3 | y 2 < zStar + δL}) =>
          Or.inl (by change zStar - y 2 + δL ≠ 0; have hy' : y 2 < zStar + δL := hy; linarith))).sub continuousOn_const))
    have hWR_open : ContinuousOn WR {y : Point3 | zStar - δR < y 2} :=
      continuousOn_const.mul (((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousOn.sub continuousOn_const).add
        continuousOn_const).rpow_const (fun y (hy : y ∈ {y : Point3 | zStar - δR < y 2}) =>
          Or.inl (by change y 2 - zStar + δR ≠ 0; have hy' : zStar - δR < y 2 := hy; linarith))).sub continuousOn_const)
    intro x _hx
    by_cases hlt : x 2 < zStar
    · have hnhds : {y : Point3 | y 2 < zStar} ∈ 𝓝 x :=
        (isOpen_lt (EuclideanSpace.proj 2).continuous continuous_const).mem_nhds hlt
      have hev : W =ᶠ[𝓝[closure D.Ω] x] WL := by
        filter_upwards [nhdsWithin_le_nhds hnhds] with y hy
        have hy' : y 2 < zStar := hy
        dsimp only [W, WL]; split_ifs <;> [rfl; linarith]
      have h1 : ContinuousAt WL x :=
        hWL_open.continuousAt ((isOpen_lt (EuclideanSpace.proj 2).continuous continuous_const).mem_nhds
          (by change x 2 < zStar + δL; linarith))
      exact h1.continuousWithinAt.congr_of_eventuallyEq hev (by dsimp only [W, WL]; split_ifs <;> [rfl; linarith])
    · by_cases hgt : zStar < x 2
      · have hnhds : {y : Point3 | zStar < y 2} ∈ 𝓝 x :=
          (isOpen_lt continuous_const (EuclideanSpace.proj 2).continuous).mem_nhds hgt
        have hev : W =ᶠ[𝓝[closure D.Ω] x] WR := by
          filter_upwards [nhdsWithin_le_nhds hnhds] with y hy
          have hy' : zStar < y 2 := hy
          dsimp only [W, WR]; split_ifs <;> [linarith; rfl]
        have h1 : ContinuousAt WR x :=
          hWR_open.continuousAt ((isOpen_lt continuous_const (EuclideanSpace.proj 2).continuous).mem_nhds
            (by change zStar - δR < x 2; linarith))
        exact h1.continuousWithinAt.congr_of_eventuallyEq hev (by dsimp only [W, WR]; split_ifs <;> [linarith; rfl])
      · have heq : x 2 = zStar := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        have hL_at : ContinuousAt WL x :=
          hWL_open.continuousAt ((isOpen_lt (EuclideanSpace.proj 2).continuous continuous_const).mem_nhds
            (by change x 2 < zStar + δL; linarith))
        have hR_at : ContinuousAt WR x :=
          hWR_open.continuousAt ((isOpen_lt continuous_const (EuclideanSpace.proj 2).continuous).mem_nhds
            (by change zStar - δR < x 2; linarith))
        have hW_eq1 : WL x = 1 ∧ WR x = 1 ∧ W x = 1 := by
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [WL]; rw [heq, sub_self, zero_add]; exact inv_mul_cancel₀ hdenL.ne'
          · dsimp only [WR]; rw [heq, sub_self, zero_add]; exact inv_mul_cancel₀ hdenR.ne'
          · dsimp only [W]; split_ifs
            · rw [heq, sub_self, zero_add]; exact inv_mul_cancel₀ hdenL.ne'
            · linarith
        rw [ContinuousWithinAt, hW_eq1.2.2, Metric.tendsto_nhds]
        intro ε hε
        have h1 := (Metric.tendsto_nhds.mp hL_at.tendsto) ε hε
        have h2 := (Metric.tendsto_nhds.mp hR_at.tendsto) ε hε
        rw [hW_eq1.1] at h1; rw [hW_eq1.2.1] at h2
        filter_upwards [nhdsWithin_le_nhds (h1.and h2)] with y ⟨hyL, hyR⟩
        dsimp only [W]; split_ifs
        · exact hyL
        · exact hyR

/-- Bulk Sturm–Picone bound on `Ω` for the two-sided spliced weight `W` (Theorem 5(b) Step 3). -/
private lemma thm_5b_bulk_bound (D : DiodeDomain) {ε₀ e m V V₀ : ℝ}
    (H : VacuumPotential D ε₀) (G : PlanarGeometry D H)
    (F : InjectedKineticFlow D ε₀ e m V V₀)
    {zStar rL rR : ℝ} (SP : SplitPlanarGreen D H G zStar)
    (hmid_meas : MeasurableSet SP.midPlane) (hmid_fin : SP.σmid SP.midPlane < ⊤)
    (hrL : 0 < rL) (hrR : 0 < rR)
    (hmatch : fB rL / (zStar / G.d) + fB rR / (1 - zStar / G.d) ≤ 0) :
    let δL : ℝ := rL * zStar
    let δR : ℝ := rR * (G.d - zStar)
    let lamL : ℝ := (δL ^ (-(1 : ℝ) / 3) - (zStar + δL) ^ (-(1 : ℝ) / 3))⁻¹
    let lamR : ℝ := (δR ^ (-(1 : ℝ) / 3) - (G.d - zStar + δR) ^ (-(1 : ℝ) / 3))⁻¹
    let W : Point3 → ℝ := fun x =>
      if x 2 ≤ zStar
      then lamL * ((zStar - x 2 + δL) ^ (-(1 : ℝ) / 3) - (zStar + δL) ^ (-(1 : ℝ) / 3))
      else lamR * ((x 2 - zStar + δR) ^ (-(1 : ℝ) / 3) - (G.d - zStar + δR) ^ (-(1 : ℝ) / 3))
    IntegrableOn (fun x => (3 / 2 : ℝ) * (W x * Real.sqrt (F.φ x + V₀) * laplacian3 F.φ x)) D.Ω volume ∧
    ∫ x in D.Ω, (3 / 2 : ℝ) * (W x * Real.sqrt (F.φ x + V₀) * laplacian3 F.φ x) ≤
      (fE rL / zStar) * V₀ ^ ((3 : ℝ) / 2) * G.A +
      (fE rR / (G.d - zStar)) * (V + V₀) ^ ((3 : ℝ) / 2) * G.A := by
  intro δL δR lamL lamR W
  have hzL : 0 < zStar := SP.hzStar_pos
  have hzR : 0 < G.d - zStar := sub_pos.mpr SP.hzStar_lt
  have hpot_nn := thm_5b_potential_nonneg D F
  have hlap_nn : ∀ x ∈ D.Ω, 0 ≤ laplacian3 F.φ x := fun x hx => by
    rw [F.gauss_law x hx, F.n_eq x hx]
    exact mul_nonneg (div_nonneg F.he.le F.hε₀.le) ENNReal.toReal_nonneg
  have hx2_Γ₀ : ∀ x ∈ D.Γ₀, x 2 = 0 := fun x hx => by
    have h1 := H.h_Γ₀ x hx; rw [G.h_eq_z x (D.Γ₀_sub hx)] at h1
    exact (div_eq_zero_iff.mp h1).resolve_right G.hd.ne'
  have hx2_Γ₁ : ∀ x ∈ D.Γ₁, x 2 = G.d := fun x hx => by
    have h1 := H.h_Γ₁ x hx; rw [G.h_eq_z x (D.Γ₁_sub hx)] at h1
    exact (div_eq_one_iff_eq G.hd.ne').mp h1
  have hgrad_h : ∀ x ∈ D.Ω, grad3 H.h x = (1 / G.d) • e3 2 := by
    intro x hx
    have heq : H.h =ᶠ[𝓝 x] fun y => y 2 / G.d := by
      filter_upwards [D.isOpen_Ω.mem_nhds hx] with y hy; exact G.h_eq_z y (subset_closure hy)
    ext i
    rw [grad3_apply, partial3_congr_nhds i heq]
    have hfd : HasFDerivAt (fun y : Point3 => y 2 / G.d)
        ((1 / G.d) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) x := by
      simpa [div_eq_mul_inv, mul_comm] using
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := x)).const_mul (1 / G.d)
    rw [partial3, hfd.fderiv]; simp [PiLp.smul_apply, e3, EuclideanSpace.proj, eq_comm]
  have he3_ΓN : ∀ x ∈ D.ΓN, inner ℝ (e3 2) (D.ν x) = 0 := by
    intro x hx
    have hlim : Tendsto (grad3 H.h) (𝓝[D.Ω] x) (𝓝 (grad3 H.h x)) :=
      (H.contOn_grad_h x (D.ΓN_sub hx)).mono_left (nhdsWithin_mono x subset_closure)
    have : NeBot (𝓝[D.Ω] x) := mem_closure_iff_nhdsWithin_neBot.mp (D.ΓN_sub hx)
    have hg_eq : grad3 H.h x = (1 / G.d) • e3 2 :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun y hy => (hgrad_h y hy).symm))
    have h0 := H.h_ΓN x hx
    rw [hg_eq, inner_smul_left, conj_trivial] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by have := G.hd; positivity)
  have hδL : 0 < δL := mul_pos hrL hzL
  have hδR : 0 < δR := mul_pos hrR hzR
  have hdenL : 0 < δL ^ (-(1 : ℝ) / 3) - (zStar + δL) ^ (-(1 : ℝ) / 3) := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hδL.le,
      Real.rpow_neg (by linarith : (0 : ℝ) ≤ zStar + δL)]
    have hlt : δL ^ ((1 : ℝ) / 3) < (zStar + δL) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow hδL.le (by linarith) (by norm_num)
    have := inv_strictAnti₀ (Real.rpow_pos_of_pos hδL _) hlt
    linarith
  have hdenR : 0 < δR ^ (-(1 : ℝ) / 3) - (G.d - zStar + δR) ^ (-(1 : ℝ) / 3) := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hδR.le,
      Real.rpow_neg (by linarith : (0 : ℝ) ≤ G.d - zStar + δR)]
    have hlt : δR ^ ((1 : ℝ) / 3) < (G.d - zStar + δR) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow hδR.le (by linarith) (by norm_num)
    have := inv_strictAnti₀ (Real.rpow_pos_of_pos hδR _) hlt
    linarith
  let ηL : Point3 → ℝ := fun x => zStar - x 2 + δL
  let ηR : Point3 → ℝ := fun x => x 2 - zStar + δR
  let WL : Point3 → ℝ := fun x => lamL * ((ηL x) ^ (-(1 : ℝ) / 3) - (zStar + δL) ^ (-(1 : ℝ) / 3))
  let WR : Point3 → ℝ := fun x => lamR * ((ηR x) ^ (-(1 : ℝ) / 3) - (G.d - zStar + δR) ^ (-(1 : ℝ) / 3))
  have ⟨hEL, hBL, _⟩ := thm_5b_scale_identities zStar rL hzL hrL
  have ⟨hER, hBR, _⟩ := thm_5b_scale_identities (G.d - zStar) rR hzR hrR
  change (lamL / 3) * (zStar + δL) ^ (-(4 : ℝ) / 3) = fE rL / zStar at hEL
  change -(lamL / 3) * δL ^ (-(4 : ℝ) / 3) + (4 / 3 : ℝ) * δL⁻¹ = fB rL / zStar at hBL
  change (lamR / 3) * (G.d - zStar + δR) ^ (-(4 : ℝ) / 3) = fE rR / (G.d - zStar) at hER
  change -(lamR / 3) * δR ^ (-(4 : ℝ) / 3) + (4 / 3 : ℝ) * δR⁻¹ = fB rR / (G.d - zStar) at hBR
  have ⟨hW_nonneg, hW_cont⟩ := thm_5b_spliced_weight_props D H G hzL hzR hrL hrR
  have hΩL_open : IsOpen SP.ΩL := by
    rw [SP.ΩL_eq]; exact D.isOpen_Ω.inter (isOpen_lt (EuclideanSpace.proj 2).continuous continuous_const)
  have hΩR_open : IsOpen SP.ΩR := by
    rw [SP.ΩR_eq]; exact D.isOpen_Ω.inter (isOpen_lt continuous_const (EuclideanSpace.proj 2).continuous)
  have hΩL_sub : SP.ΩL ⊆ D.Ω := fun x hx => by rw [SP.ΩL_eq] at hx; exact hx.1
  have hΩR_sub : SP.ΩR ⊆ D.Ω := fun x hx => by rw [SP.ΩR_eq] at hx; exact hx.1
  have hclL_le : ∀ x ∈ closure SP.ΩL, x 2 ≤ zStar := by
    intro x hx
    have hsub : closure SP.ΩL ⊆ {y : Point3 | y 2 ≤ zStar} :=
      closure_minimal (fun y hy => by rw [SP.ΩL_eq] at hy; exact hy.2.le)
        (isClosed_le (EuclideanSpace.proj 2).continuous continuous_const)
    exact hsub hx
  have hclR_ge : ∀ x ∈ closure SP.ΩR, zStar ≤ x 2 := by
    intro x hx
    have hsub : closure SP.ΩR ⊆ {y : Point3 | zStar ≤ y 2} :=
      closure_minimal (fun y hy => by rw [SP.ΩR_eq] at hy; exact hy.2.le)
        (isClosed_le continuous_const (EuclideanSpace.proj 2).continuous)
    exact hsub hx
  have hclL_sub : closure SP.ΩL ⊆ closure D.Ω := closure_mono hΩL_sub
  have hclR_sub : closure SP.ΩR ⊆ closure D.Ω := closure_mono hΩR_sub
  -- Smoothness and exact derivatives of `ηL, WL` on `{y | y 2 < zStar + δL}` and `ηR, WR` on `{y | zStar - δR < y 2}`
  have hηL_pos_cl : ∀ x ∈ closure SP.ΩL, 0 < ηL x := fun x hx => by
    dsimp only [ηL]; linarith [hclL_le x hx]
  have hηR_pos_cl : ∀ x ∈ closure SP.ΩR, 0 < ηR x := fun x hx => by
    dsimp only [ηR]; linarith [hclR_ge x hx]
  have hgrad_ηL : ∀ x, grad3 ηL x = -(e3 2) := fun x => by
    have hfd : HasFDerivAt ηL (-(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) x := by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := x)).const_sub zStar |>.add_const δL
      exact h1
    ext i; rw [grad3_apply, partial3, hfd.fderiv]; simp [e3, EuclideanSpace.proj, eq_comm]
  have hgrad_ηR : ∀ x, grad3 ηR x = e3 2 := fun x => by
    have hfd : HasFDerivAt ηR (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x := by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := x)).sub_const zStar |>.add_const δR
      exact h1
    ext i; rw [grad3_apply, partial3, hfd.fderiv]; simp [e3, EuclideanSpace.proj, eq_comm]
  have hgrad_WL : ∀ x, 0 < ηL x → grad3 WL x = ((lamL / 3) * (ηL x) ^ (-(4 : ℝ) / 3)) • e3 2 := by
    intro x hpos
    have hdη : DifferentiableAt ℝ ηL x :=
      ((differentiableAt_const zStar).sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt).add
        (differentiableAt_const δL)
    have hrp : HasDerivAt (fun t : ℝ => lamL * (t ^ (-(1 : ℝ) / 3) - (zStar + δL) ^ (-(1 : ℝ) / 3)))
        (-(lamL / 3) * (ηL x) ^ (-(4 : ℝ) / 3)) (ηL x) := by
      have h1 := ((Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 3) (Or.inl hpos.ne')).sub_const
        ((zStar + δL) ^ (-(1 : ℝ) / 3))).const_mul lamL
      rw [show -(1 : ℝ) / 3 - 1 = -(4 : ℝ) / 3 by norm_num] at h1
      have : lamL * (-(1 : ℝ) / 3 * (ηL x) ^ (-(4 : ℝ) / 3)) = -(lamL / 3) * (ηL x) ^ (-(4 : ℝ) / 3) := by ring
      rwa [this] at h1
    have hc := grad3_comp_real hrp hdη
    rw [hgrad_ηL x, smul_neg, ← neg_smul] at hc
    simpa [WL, neg_mul] using hc
  have hgrad_WR : ∀ x, 0 < ηR x → grad3 WR x = (-((lamR / 3) * (ηR x) ^ (-(4 : ℝ) / 3))) • e3 2 := by
    intro x hpos
    have hdη : DifferentiableAt ℝ ηR x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt.sub (differentiableAt_const zStar)).add
        (differentiableAt_const δR)
    have hrp : HasDerivAt (fun t : ℝ => lamR * (t ^ (-(1 : ℝ) / 3) - (G.d - zStar + δR) ^ (-(1 : ℝ) / 3)))
        (-(lamR / 3) * (ηR x) ^ (-(4 : ℝ) / 3)) (ηR x) := by
      have h1 := ((Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 3) (Or.inl hpos.ne')).sub_const
        ((G.d - zStar + δR) ^ (-(1 : ℝ) / 3))).const_mul lamR
      rw [show -(1 : ℝ) / 3 - 1 = -(4 : ℝ) / 3 by norm_num] at h1
      have : lamR * (-(1 : ℝ) / 3 * (ηR x) ^ (-(4 : ℝ) / 3)) = -(lamR / 3) * (ηR x) ^ (-(4 : ℝ) / 3) := by ring
      rwa [this] at h1
    have hc := grad3_comp_real hrp hdη
    rw [hgrad_ηR x] at hc
    simpa [WR, neg_mul] using hc
  have hcd_ηL : ContDiffOn ℝ 2 ηL SP.ΩL :=
    (contDiffOn_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn).add contDiffOn_const
  have hcd_ηR : ContDiffOn ℝ 2 ηR SP.ΩR :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn.sub contDiffOn_const).add contDiffOn_const
  have hcd_WL : ContDiffOn ℝ 2 WL SP.ΩL :=
    contDiffOn_const.mul ((hcd_ηL.rpow_const_of_ne fun x hx => (hηL_pos_cl x (subset_closure hx)).ne').sub contDiffOn_const)
  have hcd_WR : ContDiffOn ℝ 2 WR SP.ΩR :=
    contDiffOn_const.mul ((hcd_ηR.rpow_const_of_ne fun x hx => (hηR_pos_cl x (subset_closure hx)).ne').sub contDiffOn_const)
  have hlap_ηL : ∀ x ∈ SP.ΩL, laplacian3 ηL x = 0 := fun x hx => by
    unfold laplacian3
    have h0 : ∀ i : Fin 3, partial3 i (partial3 i ηL) x = 0 := fun i => by
      have heq : partial3 i ηL =ᶠ[𝓝 x] fun _ => -(e3 2 i) :=
        Eventually.of_forall fun y => by rw [← grad3_apply, hgrad_ηL y]; simp
      rw [partial3_congr_nhds i heq, partial3_const]
    simp [h0]
  have hlap_ηR : ∀ x ∈ SP.ΩR, laplacian3 ηR x = 0 := fun x hx => by
    unfold laplacian3
    have h0 : ∀ i : Fin 3, partial3 i (partial3 i ηR) x = 0 := fun i => by
      have heq : partial3 i ηR =ᶠ[𝓝 x] fun _ => e3 2 i :=
        Eventually.of_forall fun y => by rw [← grad3_apply, hgrad_ηR y]
      rw [partial3_congr_nhds i heq, partial3_const]
    simp [h0]
  have hSP_L : ∀ x ∈ SP.ΩL,
      laplacian3 WL x + (4 / 3 : ℝ) * (inner ℝ (grad3 WL x) (grad3 ηL x) / ηL x) +
        (4 / 3 : ℝ) * WL x * (laplacian3 ηL x / ηL x) = 0 := by
    intro x hx
    have hpos := hηL_pos_cl x (subset_closure hx)
    have hlap : laplacian3 WL x = (4 / 9 : ℝ) * lamL * (ηL x) ^ (-(7 : ℝ) / 3) := by
      unfold laplacian3
      rw [Fin.sum_univ_three]
      have h01 : ∀ i : Fin 3, i ≠ 2 → partial3 i (partial3 i WL) x = 0 := fun i hi => by
        have heq : partial3 i WL =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [hΩL_open.mem_nhds hx] with y hy
          rw [← grad3_apply, hgrad_WL y (hηL_pos_cl y (subset_closure hy))]
          simp [e3, hi]
        rw [partial3_congr_nhds i heq, partial3_const]
      have h2 : partial3 2 (partial3 2 WL) x = (4 / 9 : ℝ) * lamL * (ηL x) ^ (-(7 : ℝ) / 3) := by
        have heq : partial3 2 WL =ᶠ[𝓝 x] fun y => (lamL / 3) * (ηL y) ^ (-(4 : ℝ) / 3) := by
          filter_upwards [hΩL_open.mem_nhds hx] with y hy
          rw [← grad3_apply, hgrad_WL y (hηL_pos_cl y (subset_closure hy))]
          simp [e3]
        rw [partial3_congr_nhds 2 heq]
        have hdη := differentiableAt_of_contDiffOn hΩL_open (by decide) hcd_ηL hx
        have hrp := (Real.hasDerivAt_rpow_const (p := -(4 : ℝ) / 3) (Or.inl hpos.ne')).const_mul (lamL / 3)
        rw [show -(4 : ℝ) / 3 - 1 = -(7 : ℝ) / 3 by norm_num] at hrp
        rw [partial3_comp_real 2 hrp hdη, ← grad3_apply, hgrad_ηL x]
        simp [e3]; ring
      rw [h01 0 (by decide), h01 1 (by decide), h2]; ring
    rw [hlap, hgrad_WL x hpos, hgrad_ηL x, hlap_ηL x hx, zero_div, mul_zero, add_zero,
      inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq, norm_e3, one_pow, conj_trivial]
    have hpow : (ηL x) ^ (-(4 : ℝ) / 3) / ηL x = (ηL x) ^ (-(7 : ℝ) / 3) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (ηL x)]
      rw [← Real.rpow_sub hpos]; congr 1; norm_num
    have : (lamL / 3) * (ηL x) ^ (-(4 : ℝ) / 3) * -1 / ηL x = -(lamL / 3) * ((ηL x) ^ (-(4 : ℝ) / 3) / ηL x) := by ring
    rw [this, hpow]; ring
  have hSP_R : ∀ x ∈ SP.ΩR,
      laplacian3 WR x + (4 / 3 : ℝ) * (inner ℝ (grad3 WR x) (grad3 ηR x) / ηR x) +
        (4 / 3 : ℝ) * WR x * (laplacian3 ηR x / ηR x) = 0 := by
    intro x hx
    have hpos := hηR_pos_cl x (subset_closure hx)
    have hlap : laplacian3 WR x = (4 / 9 : ℝ) * lamR * (ηR x) ^ (-(7 : ℝ) / 3) := by
      unfold laplacian3
      rw [Fin.sum_univ_three]
      have h01 : ∀ i : Fin 3, i ≠ 2 → partial3 i (partial3 i WR) x = 0 := fun i hi => by
        have heq : partial3 i WR =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [hΩR_open.mem_nhds hx] with y hy
          rw [← grad3_apply, hgrad_WR y (hηR_pos_cl y (subset_closure hy))]
          simp [e3, hi]
        rw [partial3_congr_nhds i heq, partial3_const]
      have h2 : partial3 2 (partial3 2 WR) x = (4 / 9 : ℝ) * lamR * (ηR x) ^ (-(7 : ℝ) / 3) := by
        have heq : partial3 2 WR =ᶠ[𝓝 x] fun y => -(lamR / 3) * (ηR y) ^ (-(4 : ℝ) / 3) := by
          filter_upwards [hΩR_open.mem_nhds hx] with y hy
          rw [← grad3_apply, hgrad_WR y (hηR_pos_cl y (subset_closure hy))]
          simp [e3]
        rw [partial3_congr_nhds 2 heq]
        have hdη := differentiableAt_of_contDiffOn hΩR_open (by decide) hcd_ηR hx
        have hrp := (Real.hasDerivAt_rpow_const (p := -(4 : ℝ) / 3) (Or.inl hpos.ne')).const_mul (-(lamR / 3))
        rw [show -(4 : ℝ) / 3 - 1 = -(7 : ℝ) / 3 by norm_num] at hrp
        rw [partial3_comp_real 2 hrp hdη, ← grad3_apply, hgrad_ηR x]
        simp [e3]; ring
      rw [h01 0 (by decide), h01 1 (by decide), h2]; ring
    rw [hlap, hgrad_WR x hpos, hgrad_ηR x, hlap_ηR x hx, zero_div, mul_zero, add_zero,
      inner_smul_left, real_inner_self_eq_norm_sq, norm_e3, one_pow, conj_trivial]
    have hpow : (ηR x) ^ (-(4 : ℝ) / 3) / ηR x = (ηR x) ^ (-(7 : ℝ) / 3) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (ηR x)]
      rw [← Real.rpow_sub hpos]; congr 1; norm_num
    have : -((lamR / 3) * (ηR x) ^ (-(4 : ℝ) / 3)) * 1 / ηR x = -(lamR / 3) * ((ηR x) ^ (-(4 : ℝ) / 3) / ηR x) := by ring
    rw [this, hpow]; ring
  -- Apply `div3_master_field` on `ΩL` and `ΩR` for any `δ > 0` and pass `δ ↓ 0`!
  let φt : Point3 → ℝ := fun x => F.φ x + V₀
  have hlap_φt : ∀ x ∈ D.Ω, laplacian3 φt x = laplacian3 F.φ x := fun x hx =>
    laplacian3_add_const D.isOpen_Ω V₀ F.contDiff_φ hx
  have hgrad_φt : ∀ x ∈ D.Ω, grad3 φt x = grad3 F.φ x := fun x hx =>
    grad3_add_const F.φ V₀ (differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) F.contDiff_φ hx)
  have hInt_bulk : IntegrableOn (fun x => (3 / 2 : ℝ) * (W x * Real.sqrt (φt x) * laplacian3 F.φ x))
      D.Ω volume := by
    have hcont : ContinuousOn (fun x => (3 / 2 : ℝ) * (W x * Real.sqrt (φt x))) (closure D.Ω) :=
      continuousOn_const.mul (hW_cont.mul ((F.contOn_φ.add continuousOn_const).sqrt))
    rcases D.isCompact_closure_Ω.exists_bound_of_continuousOn hcont with ⟨M, hM⟩
    refine IntegrableOn.congr_fun
      (F.int_lap_φ.bdd_mul (c := M) ((hcont.mono subset_closure).aestronglyMeasurable D.isOpen_Ω.measurableSet)
        (by filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet] with x hx; exact hM x (subset_closure hx)))
      (fun x _ => by ring) D.isOpen_Ω.measurableSet
  -- Key bulk bound for every `δ > 0`, obtained by summing `SP.gauss_green_L` and `SP.gauss_green_R`!
  have hbulk_delta : ∀ δ > 0,
      ∫ x in D.Ω, (3 / 2 : ℝ) * (W x * Real.sqrt (φt x) * laplacian3 F.φ x) ≤
        (fE rL / zStar) * (V₀ + δ) ^ ((3 : ℝ) / 2) * G.A +
        (fE rR / (G.d - zStar)) * (V + V₀ + δ) ^ ((3 : ℝ) / 2) * G.A := by
    intro δ hδ
    have hpos_cl : ∀ x ∈ closure D.Ω, 0 < φt x + δ := fun x hx => by
      dsimp only [φt]; linarith [hpot_nn x hx]
    let FL : Point3 → Point3 := fun y =>
      (WL y * ((3 / 2 : ℝ) * (φt y + δ) ^ ((1 : ℝ) / 2))) • grad3 F.φ y -
      ((φt y + δ) ^ ((3 : ℝ) / 2)) • (((lamL / 3) * (ηL y) ^ (-(4 : ℝ) / 3)) • e3 2) -
      ((4 / 3 : ℝ) * WL y * (φt y + δ) ^ ((3 : ℝ) / 2) / ηL y) • (-(e3 2))
    let FR : Point3 → Point3 := fun y =>
      (WR y * ((3 / 2 : ℝ) * (φt y + δ) ^ ((1 : ℝ) / 2))) • grad3 F.φ y -
      ((φt y + δ) ^ ((3 : ℝ) / 2)) • ((-((lamR / 3) * (ηR y) ^ (-(4 : ℝ) / 3))) • e3 2) -
      ((4 / 3 : ℝ) * WR y * (φt y + δ) ^ ((3 : ℝ) / 2) / ηR y) • e3 2
    have hFL_eq : ∀ y ∈ SP.ΩL, FL y =
        (WL y * (((1 / 2 : ℝ) + 1) * (φt y + δ) ^ ((1 : ℝ) / 2))) • grad3 φt y -
        ((φt y + δ) ^ ((1 / 2 : ℝ) + 1)) • grad3 WL y -
        ((4 * (1 / 2 : ℝ) / ((1 / 2 : ℝ) + 1)) * WL y * (φt y + δ) ^ ((1 / 2 : ℝ) + 1) / ηL y) • grad3 ηL y := by
      intro y hy
      dsimp only [FL]
      rw [hgrad_φt y (hΩL_sub hy), hgrad_WL y (hηL_pos_cl y (subset_closure hy)), hgrad_ηL y]
      norm_num
    have hFR_eq : ∀ y ∈ SP.ΩR, FR y =
        (WR y * (((1 / 2 : ℝ) + 1) * (φt y + δ) ^ ((1 : ℝ) / 2))) • grad3 φt y -
        ((φt y + δ) ^ ((1 / 2 : ℝ) + 1)) • grad3 WR y -
        ((4 * (1 / 2 : ℝ) / ((1 / 2 : ℝ) + 1)) * WR y * (φt y + δ) ^ ((1 / 2 : ℝ) + 1) / ηR y) • grad3 ηR y := by
      intro y hy
      dsimp only [FR]
      rw [hgrad_φt y (hΩR_sub hy), hgrad_WR y (hηR_pos_cl y (subset_closure hy)), hgrad_ηR y]
      norm_num
    have hdiv_FL : ∀ x ∈ SP.ΩL, div3 FL x =
        WL x * ((3 / 2 : ℝ) * (φt x + δ) ^ ((1 : ℝ) / 2) * laplacian3 F.φ x +
          (4 / 3 : ℝ) * (ηL x) ^ 2 * ‖grad3 (fun y => (φt y + δ) ^ ((3 : ℝ) / 4) / ηL y) x‖ ^ 2) := by
      intro x hx
      have hcongr : div3 FL x = div3 (fun y =>
          (WL y * ((3 / 2 : ℝ) * (φt y + δ) ^ ((1 : ℝ) / 2))) • grad3 φt y -
          ((φt y + δ) ^ ((3 : ℝ) / 2)) • grad3 WL y -
          ((4 / 3 : ℝ) * WL y * (φt y + δ) ^ ((3 : ℝ) / 2) / ηL y) • grad3 ηL y) x := by
        unfold div3
        refine Finset.sum_congr rfl fun i _ => partial3_congr_nhds i ?_
        filter_upwards [hΩL_open.mem_nhds hx] with y hy
        have h1 := hFL_eq y hy
        norm_num at h1
        exact congrArg (fun v : Point3 => v i) h1
      rw [hcongr]
      have hdm := div3_master_field hΩL_open
        ((F.contDiff_φ.mono hΩL_sub).add contDiffOn_const) hcd_WL hcd_ηL
        (p := 1 / 2) (by norm_num) hδ
        (fun y hy => hpot_nn y (subset_closure (hΩL_sub hy)))
        (fun y hy => hηL_pos_cl y (subset_closure hy)) hx
      have h43 : (4 : ℝ) * (1 / 2) / ((1 / 2 : ℝ) + 1) = 4 / 3 := by norm_num
      have h32 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
      have h34 : (3 / 2 : ℝ) / 2 = 3 / 4 := by norm_num
      dsimp only at hdm
      rw [h43, h32, h34, hSP_L x hx, mul_zero, sub_zero, hlap_φt x (hΩL_sub hx)] at hdm
      exact hdm
    have hdiv_FR : ∀ x ∈ SP.ΩR, div3 FR x =
        WR x * ((3 / 2 : ℝ) * (φt x + δ) ^ ((1 : ℝ) / 2) * laplacian3 F.φ x +
          (4 / 3 : ℝ) * (ηR x) ^ 2 * ‖grad3 (fun y => (φt y + δ) ^ ((3 : ℝ) / 4) / ηR y) x‖ ^ 2) := by
      intro x hx
      have hcongr : div3 FR x = div3 (fun y =>
          (WR y * ((3 / 2 : ℝ) * (φt y + δ) ^ ((1 : ℝ) / 2))) • grad3 φt y -
          ((φt y + δ) ^ ((3 : ℝ) / 2)) • grad3 WR y -
          ((4 / 3 : ℝ) * WR y * (φt y + δ) ^ ((3 : ℝ) / 2) / ηR y) • grad3 ηR y) x := by
        unfold div3
        refine Finset.sum_congr rfl fun i _ => partial3_congr_nhds i ?_
        filter_upwards [hΩR_open.mem_nhds hx] with y hy
        have h1 := hFR_eq y hy
        norm_num at h1
        exact congrArg (fun v : Point3 => v i) h1
      rw [hcongr]
      have hdm := div3_master_field hΩR_open
        ((F.contDiff_φ.mono hΩR_sub).add contDiffOn_const) hcd_WR hcd_ηR
        (p := 1 / 2) (by norm_num) hδ
        (fun y hy => hpot_nn y (subset_closure (hΩR_sub hy)))
        (fun y hy => hηR_pos_cl y (subset_closure hy)) hx
      have h43 : (4 : ℝ) * (1 / 2) / ((1 / 2 : ℝ) + 1) = 4 / 3 := by norm_num
      have h32 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
      have h34 : (3 / 2 : ℝ) / 2 = 3 / 4 := by norm_num
      dsimp only at hdm
      rw [h43, h32, h34, hSP_R x hx, mul_zero, sub_zero, hlap_φt x (hΩR_sub hx)] at hdm
      exact hdm
    -- Smoothness & continuity of `FL` on `ΩL`, `FR` on `ΩR`
    have hFL_cd : ContDiffOn ℝ 1 FL SP.ΩL := by
      have h1 : ContDiffOn ℝ 1 (fun y => (φt y + δ) ^ ((1 : ℝ) / 2)) SP.ΩL :=
        (((F.contDiff_φ.mono hΩL_sub).of_le (by norm_num)).add contDiffOn_const |>.add contDiffOn_const).rpow_const_of_ne
          (fun y hy => (hpos_cl y (subset_closure (hΩL_sub hy))).ne')
      have h2 : ContDiffOn ℝ 1 (fun y => (φt y + δ) ^ ((3 : ℝ) / 2)) SP.ΩL :=
        (((F.contDiff_φ.mono hΩL_sub).of_le (by norm_num)).add contDiffOn_const |>.add contDiffOn_const).rpow_const_of_ne
          (fun y hy => (hpos_cl y (subset_closure (hΩL_sub hy))).ne')
      have hWL1 : ContDiffOn ℝ 1 WL SP.ΩL := hcd_WL.of_le (by norm_num)
      have hηL1 : ContDiffOn ℝ 1 ηL SP.ΩL := hcd_ηL.of_le (by norm_num)
      have hg1 : ContDiffOn ℝ 1 (grad3 F.φ) SP.ΩL := (contDiffOn_grad3 D.isOpen_Ω F.contDiff_φ).mono hΩL_sub
      exact ((hWL1.mul (contDiffOn_const.mul h1)).smul hg1).sub
        (h2.smul ((contDiffOn_const.mul (hηL1.rpow_const_of_ne fun y hy => (hηL_pos_cl y (subset_closure hy)).ne')).smul contDiffOn_const)) |>.sub
        ((((contDiffOn_const.mul hWL1).mul h2).div hηL1 fun y hy => (hηL_pos_cl y (subset_closure hy)).ne').smul contDiffOn_const)
    have hFR_cd : ContDiffOn ℝ 1 FR SP.ΩR := by
      have h1 : ContDiffOn ℝ 1 (fun y => (φt y + δ) ^ ((1 : ℝ) / 2)) SP.ΩR :=
        (((F.contDiff_φ.mono hΩR_sub).of_le (by norm_num)).add contDiffOn_const |>.add contDiffOn_const).rpow_const_of_ne
          (fun y hy => (hpos_cl y (subset_closure (hΩR_sub hy))).ne')
      have h2 : ContDiffOn ℝ 1 (fun y => (φt y + δ) ^ ((3 : ℝ) / 2)) SP.ΩR :=
        (((F.contDiff_φ.mono hΩR_sub).of_le (by norm_num)).add contDiffOn_const |>.add contDiffOn_const).rpow_const_of_ne
          (fun y hy => (hpos_cl y (subset_closure (hΩR_sub hy))).ne')
      have hWR1 : ContDiffOn ℝ 1 WR SP.ΩR := hcd_WR.of_le (by norm_num)
      have hηR1 : ContDiffOn ℝ 1 ηR SP.ΩR := hcd_ηR.of_le (by norm_num)
      have hg1 : ContDiffOn ℝ 1 (grad3 F.φ) SP.ΩR := (contDiffOn_grad3 D.isOpen_Ω F.contDiff_φ).mono hΩR_sub
      exact ((hWR1.mul (contDiffOn_const.mul h1)).smul hg1).sub
        (h2.smul (((contDiffOn_const.mul (hηR1.rpow_const_of_ne fun y hy => (hηR_pos_cl y (subset_closure hy)).ne')).neg).smul contDiffOn_const)) |>.sub
        ((((contDiffOn_const.mul hWR1).mul h2).div hηR1 fun y hy => (hηR_pos_cl y (subset_closure hy)).ne').smul contDiffOn_const)
    have hηL_c : ContinuousOn ηL (closure SP.ΩL) :=
      (continuousOn_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousOn).add continuousOn_const
    have hηR_c : ContinuousOn ηR (closure SP.ΩR) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousOn.sub continuousOn_const).add continuousOn_const
    have hWL_c : ContinuousOn WL (closure SP.ΩL) :=
      continuousOn_const.mul ((hηL_c.rpow_const fun y hy => Or.inl (hηL_pos_cl y hy).ne').sub continuousOn_const)
    have hWR_c : ContinuousOn WR (closure SP.ΩR) :=
      continuousOn_const.mul ((hηR_c.rpow_const fun y hy => Or.inl (hηR_pos_cl y hy).ne').sub continuousOn_const)
    have hFL_cont : ContinuousOn FL (closure SP.ΩL) := by
      have h1 : ContinuousOn (fun y => (φt y + δ) ^ ((1 : ℝ) / 2)) (closure SP.ΩL) :=
        (((F.contOn_φ.mono hclL_sub).add continuousOn_const).add continuousOn_const).rpow_const
          (fun y hy => Or.inl (hpos_cl y (hclL_sub hy)).ne')
      have h2 : ContinuousOn (fun y => (φt y + δ) ^ ((3 : ℝ) / 2)) (closure SP.ΩL) :=
        (((F.contOn_φ.mono hclL_sub).add continuousOn_const).add continuousOn_const).rpow_const
          (fun y hy => Or.inl (hpos_cl y (hclL_sub hy)).ne')
      exact ((hWL_c.mul (continuousOn_const.mul h1)).smul (F.contOn_grad_φ.mono hclL_sub)).sub
        (h2.smul ((continuousOn_const.mul (hηL_c.rpow_const fun y hy => Or.inl (hηL_pos_cl y hy).ne')).smul continuousOn_const)) |>.sub
        ((((continuousOn_const.mul hWL_c).mul h2).div hηL_c fun y hy => (hηL_pos_cl y hy).ne').smul continuousOn_const)
    have hFR_cont : ContinuousOn FR (closure SP.ΩR) := by
      have h1 : ContinuousOn (fun y => (φt y + δ) ^ ((1 : ℝ) / 2)) (closure SP.ΩR) :=
        (((F.contOn_φ.mono hclR_sub).add continuousOn_const).add continuousOn_const).rpow_const
          (fun y hy => Or.inl (hpos_cl y (hclR_sub hy)).ne')
      have h2 : ContinuousOn (fun y => (φt y + δ) ^ ((3 : ℝ) / 2)) (closure SP.ΩR) :=
        (((F.contOn_φ.mono hclR_sub).add continuousOn_const).add continuousOn_const).rpow_const
          (fun y hy => Or.inl (hpos_cl y (hclR_sub hy)).ne')
      exact ((hWR_c.mul (continuousOn_const.mul h1)).smul (F.contOn_grad_φ.mono hclR_sub)).sub
        (h2.smul (((continuousOn_const.mul (hηR_c.rpow_const fun y hy => Or.inl (hηR_pos_cl y hy).ne')).neg).smul continuousOn_const)) |>.sub
        ((((continuousOn_const.mul hWR_c).mul h2).div hηR_c fun y hy => (hηR_pos_cl y hy).ne').smul continuousOn_const)
    -- Integrability of `div3 FL` on `ΩL` and `div3 FR` on `ΩR` (continuous factors times integrable `laplacian3 φ` + continuous gradient squared on compact closure!)
    have hInt_divFL : IntegrableOn (div3 FL) SP.ΩL volume := by
      have hInt_1 : IntegrableOn (fun x => WL x * ((3 / 2 : ℝ) * (φt x + δ) ^ ((1 : ℝ) / 2) * laplacian3 F.φ x))
          SP.ΩL volume := by
        have hc : ContinuousOn (fun x => WL x * ((3 / 2 : ℝ) * (φt x + δ) ^ ((1 : ℝ) / 2))) (closure SP.ΩL) :=
          hWL_c.mul (continuousOn_const.mul
            ((((F.contOn_φ.mono hclL_sub).add continuousOn_const).add continuousOn_const).rpow_const
              fun y hy => Or.inl (hpos_cl y (hclL_sub hy)).ne'))
        rcases (D.isCompact_closure_Ω.of_isClosed_subset isClosed_closure hclL_sub).exists_bound_of_continuousOn hc with ⟨M, hM⟩
        exact IntegrableOn.congr_fun
          ((F.int_lap_φ.mono_set hΩL_sub).bdd_mul (c := M)
            ((hc.mono subset_closure).aestronglyMeasurable hΩL_open.measurableSet)
            (by filter_upwards [ae_restrict_mem hΩL_open.measurableSet] with x hx; exact hM x (subset_closure hx)))
          (fun x _ => by ring) hΩL_open.measurableSet
      have hInt_2 : IntegrableOn (fun x => WL x * ((4 / 3 : ℝ) * (ηL x) ^ 2 *
          ‖grad3 (fun y => (φt y + δ) ^ ((3 : ℝ) / 4) / ηL y) x‖ ^ 2)) SP.ΩL volume := by
        have hc_g : ContinuousOn (fun x =>
            WL x * ((4 / 3 : ℝ) * (ηL x) ^ 2 *
              ‖((3 / 4 : ℝ) * (φt x + δ) ^ (-(1 : ℝ) / 4) / ηL x) • grad3 F.φ x -
               ((φt x + δ) ^ ((3 : ℝ) / 4) / (ηL x) ^ 2) • (-(e3 2))‖ ^ 2)) (closure SP.ΩL) := by
          have ha : ContinuousOn (fun x => ((3 / 4 : ℝ) * (φt x + δ) ^ (-(1 : ℝ) / 4) / ηL x) • grad3 F.φ x)
              (closure SP.ΩL) :=
            ((continuousOn_const.mul ((((F.contOn_φ.mono hclL_sub).add continuousOn_const).add continuousOn_const).rpow_const
              fun y hy => Or.inl (hpos_cl y (hclL_sub hy)).ne')).div hηL_c fun y hy => (hηL_pos_cl y hy).ne').smul
              (F.contOn_grad_φ.mono hclL_sub)
          have hb : ContinuousOn (fun x => ((φt x + δ) ^ ((3 : ℝ) / 4) / (ηL x) ^ 2) • (-(e3 2)))
              (closure SP.ΩL) :=
            (((((F.contOn_φ.mono hclL_sub).add continuousOn_const).add continuousOn_const).rpow_const
              fun y hy => Or.inl (hpos_cl y (hclL_sub hy)).ne').div (hηL_c.pow 2)
              fun y hy => pow_ne_zero 2 (hηL_pos_cl y hy).ne').smul continuousOn_const
          exact hWL_c.mul ((continuousOn_const.mul (hηL_c.pow 2)).mul ((ha.sub hb).norm.pow 2))
        refine ((hc_g.integrableOn_compact
          (D.isCompact_closure_Ω.of_isClosed_subset isClosed_closure hclL_sub)).mono_set subset_closure).congr_fun
          (fun x hx => ?_) hΩL_open.measurableSet
        have hpos := hpos_cl x (subset_closure (hΩL_sub hx))
        have hηpos := hηL_pos_cl x (subset_closure hx)
        have hdφ := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) F.contDiff_φ (hΩL_sub hx)
        have hdφt : DifferentiableAt ℝ (fun y => φt y + δ) x := (hdφ.add (differentiableAt_const V₀)).add (differentiableAt_const δ)
        have hdu : DifferentiableAt ℝ (fun y => (φt y + δ) ^ ((3 : ℝ) / 4)) x :=
          differentiableAt_rpow_of_pos hdφt hpos.ne'
        have hdη := differentiableAt_of_contDiffOn hΩL_open (by decide) hcd_ηL hx
        have hg_eq : grad3 (fun y => (φt y + δ) ^ ((3 : ℝ) / 4) / ηL y) x =
            ((3 / 4 : ℝ) * (φt x + δ) ^ (-(1 : ℝ) / 4) / ηL x) • grad3 F.φ x -
            ((φt x + δ) ^ ((3 : ℝ) / 4) / (ηL x) ^ 2) • (-(e3 2)) := by
          ext i
          simp only [grad3_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          rw [partial3_div i _ ηL hdu hdη hηpos.ne',
            show partial3 i ηL x = (-(e3 2)) i by rw [← grad3_apply, hgrad_ηL x]]
          have hpu : partial3 i (fun y => (φt y + δ) ^ ((3 : ℝ) / 4)) x =
              (3 / 4 : ℝ) * (φt x + δ) ^ (-(1 : ℝ) / 4) * partial3 i F.φ x := by
            have hd1 := Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 4) (Or.inl hpos.ne')
            rw [show (3 : ℝ) / 4 - 1 = -(1 : ℝ) / 4 by norm_num] at hd1
            rw [partial3_comp_real i hd1 hdφt, partial3_add_const i φt δ (hdφ.add (differentiableAt_const V₀)),
              partial3_add_const i F.φ V₀ hdφ]
          rw [hpu]; field_simp [hηpos.ne']
        rw [hg_eq]
      exact (hInt_1.add hInt_2).congr_fun (fun x hx => by
        dsimp only [Pi.add_apply]; rw [hdiv_FL x hx]; ring) hΩL_open.measurableSet
    have hInt_divFR : IntegrableOn (div3 FR) SP.ΩR volume := by
      have hInt_1 : IntegrableOn (fun x => WR x * ((3 / 2 : ℝ) * (φt x + δ) ^ ((1 : ℝ) / 2) * laplacian3 F.φ x))
          SP.ΩR volume := by
        have hc : ContinuousOn (fun x => WR x * ((3 / 2 : ℝ) * (φt x + δ) ^ ((1 : ℝ) / 2))) (closure SP.ΩR) :=
          hWR_c.mul (continuousOn_const.mul
            ((((F.contOn_φ.mono hclR_sub).add continuousOn_const).add continuousOn_const).rpow_const
              fun y hy => Or.inl (hpos_cl y (hclR_sub hy)).ne'))
        rcases (D.isCompact_closure_Ω.of_isClosed_subset isClosed_closure hclR_sub).exists_bound_of_continuousOn hc with ⟨M, hM⟩
        exact IntegrableOn.congr_fun
          ((F.int_lap_φ.mono_set hΩR_sub).bdd_mul (c := M)
            ((hc.mono subset_closure).aestronglyMeasurable hΩR_open.measurableSet)
            (by filter_upwards [ae_restrict_mem hΩR_open.measurableSet] with x hx; exact hM x (subset_closure hx)))
          (fun x _ => by ring) hΩR_open.measurableSet
      have hInt_2 : IntegrableOn (fun x => WR x * ((4 / 3 : ℝ) * (ηR x) ^ 2 *
          ‖grad3 (fun y => (φt y + δ) ^ ((3 : ℝ) / 4) / ηR y) x‖ ^ 2)) SP.ΩR volume := by
        have hc_g : ContinuousOn (fun x =>
            WR x * ((4 / 3 : ℝ) * (ηR x) ^ 2 *
              ‖((3 / 4 : ℝ) * (φt x + δ) ^ (-(1 : ℝ) / 4) / ηR x) • grad3 F.φ x -
               ((φt x + δ) ^ ((3 : ℝ) / 4) / (ηR x) ^ 2) • e3 2‖ ^ 2)) (closure SP.ΩR) := by
          have ha : ContinuousOn (fun x => ((3 / 4 : ℝ) * (φt x + δ) ^ (-(1 : ℝ) / 4) / ηR x) • grad3 F.φ x)
              (closure SP.ΩR) :=
            ((continuousOn_const.mul ((((F.contOn_φ.mono hclR_sub).add continuousOn_const).add continuousOn_const).rpow_const
              fun y hy => Or.inl (hpos_cl y (hclR_sub hy)).ne')).div hηR_c fun y hy => (hηR_pos_cl y hy).ne').smul
              (F.contOn_grad_φ.mono hclR_sub)
          have hb : ContinuousOn (fun x => ((φt x + δ) ^ ((3 : ℝ) / 4) / (ηR x) ^ 2) • e3 2)
              (closure SP.ΩR) :=
            (((((F.contOn_φ.mono hclR_sub).add continuousOn_const).add continuousOn_const).rpow_const
              fun y hy => Or.inl (hpos_cl y (hclR_sub hy)).ne').div (hηR_c.pow 2)
              fun y hy => pow_ne_zero 2 (hηR_pos_cl y hy).ne').smul continuousOn_const
          exact hWR_c.mul ((continuousOn_const.mul (hηR_c.pow 2)).mul ((ha.sub hb).norm.pow 2))
        refine ((hc_g.integrableOn_compact
          (D.isCompact_closure_Ω.of_isClosed_subset isClosed_closure hclR_sub)).mono_set subset_closure).congr_fun
          (fun x hx => ?_) hΩR_open.measurableSet
        have hpos := hpos_cl x (subset_closure (hΩR_sub hx))
        have hηpos := hηR_pos_cl x (subset_closure hx)
        have hdφ := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) F.contDiff_φ (hΩR_sub hx)
        have hdφt : DifferentiableAt ℝ (fun y => φt y + δ) x := (hdφ.add (differentiableAt_const V₀)).add (differentiableAt_const δ)
        have hdu : DifferentiableAt ℝ (fun y => (φt y + δ) ^ ((3 : ℝ) / 4)) x :=
          differentiableAt_rpow_of_pos hdφt hpos.ne'
        have hdη := differentiableAt_of_contDiffOn hΩR_open (by decide) hcd_ηR hx
        have hg_eq : grad3 (fun y => (φt y + δ) ^ ((3 : ℝ) / 4) / ηR y) x =
            ((3 / 4 : ℝ) * (φt x + δ) ^ (-(1 : ℝ) / 4) / ηR x) • grad3 F.φ x -
            ((φt x + δ) ^ ((3 : ℝ) / 4) / (ηR x) ^ 2) • e3 2 := by
          ext i
          simp only [grad3_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          rw [partial3_div i _ ηR hdu hdη hηpos.ne',
            show partial3 i ηR x = e3 2 i by rw [← grad3_apply, hgrad_ηR x]]
          have hpu : partial3 i (fun y => (φt y + δ) ^ ((3 : ℝ) / 4)) x =
              (3 / 4 : ℝ) * (φt x + δ) ^ (-(1 : ℝ) / 4) * partial3 i F.φ x := by
            have hd1 := Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 4) (Or.inl hpos.ne')
            rw [show (3 : ℝ) / 4 - 1 = -(1 : ℝ) / 4 by norm_num] at hd1
            rw [partial3_comp_real i hd1 hdφt, partial3_add_const i φt δ (hdφ.add (differentiableAt_const V₀)),
              partial3_add_const i F.φ V₀ hdφ]
          rw [hpu]; field_simp [hηpos.ne']
        rw [hg_eq]
      exact (hInt_1.add hInt_2).congr_fun (fun x hx => by
        dsimp only [Pi.add_apply]; rw [hdiv_FR x hx]; ring) hΩR_open.measurableSet
    -- Boundary fluxes of `FL` and `FR` on `Γ₀`, `Γ₁`, `Γ_N`, and `midPlane`
    have hFL_Γ₀ : ∀ x ∈ D.Γ₀, inner ℝ (FL x) (D.ν x) = (fE rL / zStar) * (V₀ + δ) ^ ((3 : ℝ) / 2) := by
      intro x hx
      have hWL0 : WL x = 0 := by dsimp only [WL, ηL]; rw [hx2_Γ₀ x hx, sub_zero, sub_self, mul_zero]
      have hη0 : ηL x = zStar + δL := by dsimp only [ηL]; rw [hx2_Γ₀ x hx, sub_zero]
      have hφ0 : φt x = V₀ := by dsimp only [φt]; rw [F.φ_Γ₀ x hx, zero_add]
      dsimp only [FL]
      rw [hWL0, hη0, hφ0, SP.ν_Γ₀ x hx]
      simp only [zero_mul, mul_zero, zero_div, zero_smul, zero_sub, sub_zero,
        inner_neg_left, inner_neg_right, inner_smul_left, real_inner_self_eq_norm_sq, norm_e3, one_pow,
        conj_trivial, neg_neg, mul_one]
      rw [mul_comm, hEL]
    have hFR_Γ₁ : ∀ x ∈ D.Γ₁, inner ℝ (FR x) (D.ν x) = (fE rR / (G.d - zStar)) * (V + V₀ + δ) ^ ((3 : ℝ) / 2) := by
      intro x hx
      have hWR0 : WR x = 0 := by dsimp only [WR, ηR]; rw [hx2_Γ₁ x hx, sub_self, mul_zero]
      have hη1 : ηR x = G.d - zStar + δR := by dsimp only [ηR]; rw [hx2_Γ₁ x hx]
      have hφ1 : φt x = V + V₀ := by dsimp only [φt]; rw [F.φ_Γ₁ x hx]
      dsimp only [FR]
      rw [hWR0, hη1, hφ1, SP.ν_Γ₁ x hx]
      simp only [zero_mul, mul_zero, zero_div, zero_smul, zero_sub, sub_zero,
        inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq, norm_e3, one_pow,
        conj_trivial, mul_one]
      rw [mul_comm, hER]; ring
    have hFL_ΓN : ∀ x ∈ D.ΓN, inner ℝ (FL x) (D.ν x) = 0 := fun x hx => by
      dsimp only [FL]
      simp only [inner_sub_left, inner_smul_left, inner_neg_left, F.φ_ΓN x hx, he3_ΓN x hx,
        mul_zero, neg_zero, sub_zero]
    have hFR_ΓN : ∀ x ∈ D.ΓN, inner ℝ (FR x) (D.ν x) = 0 := fun x hx => by
      dsimp only [FR]
      simp only [inner_sub_left, inner_smul_left, F.φ_ΓN x hx, he3_ΓN x hx, mul_zero, sub_zero]
    have hmid_sum : ∀ x ∈ SP.midPlane,
        inner ℝ (FL x) (e3 2) + inner ℝ (FR x) (-(e3 2)) =
          (fB rL / zStar + fB rR / (G.d - zStar)) * (φt x + δ) ^ ((3 : ℝ) / 2) := by
      intro x hx
      have hxz := SP.midPlane_z x hx
      have hWL1 : WL x = 1 := by dsimp only [WL, ηL]; rw [hxz, sub_self, zero_add]; exact inv_mul_cancel₀ hdenL.ne'
      have hWR1 : WR x = 1 := by dsimp only [WR, ηR]; rw [hxz, sub_self, zero_add]; exact inv_mul_cancel₀ hdenR.ne'
      have hηL1 : ηL x = δL := by dsimp only [ηL]; rw [hxz, sub_self, zero_add]
      have hηR1 : ηR x = δR := by dsimp only [ηR]; rw [hxz, sub_self, zero_add]
      dsimp only [FL, FR]
      rw [hWL1, hWR1, hηL1, hηR1]
      simp only [one_mul, mul_one, inner_sub_left, inner_smul_left, inner_neg_left, inner_neg_right,
        real_inner_self_eq_norm_sq, norm_e3, one_pow, conj_trivial]
      have hL_part : -(φt x + δ) ^ ((3 : ℝ) / 2) * (lamL / 3 * δL ^ (-(4 : ℝ) / 3)) -
          -((4 / 3 : ℝ) * (φt x + δ) ^ ((3 : ℝ) / 2) / δL) =
          (fB rL / zStar) * (φt x + δ) ^ ((3 : ℝ) / 2) := by
        rw [← hBL]; rw [div_eq_mul_inv]; ring
      have hR_part : -(φt x + δ) ^ ((3 : ℝ) / 2) * (lamR / 3 * δR ^ (-(4 : ℝ) / 3)) +
          (4 / 3 : ℝ) * (φt x + δ) ^ ((3 : ℝ) / 2) / δR =
          (fB rR / (G.d - zStar)) * (φt x + δ) ^ ((3 : ℝ) / 2) := by
        rw [← hBR]; rw [div_eq_mul_inv]; ring
      linarith
    -- Integrability on `Γ₀, Γ₁` (constant functions on finite measure!) and `midPlane`
    have hInt_FL_Γ₀ : IntegrableOn (fun x => inner ℝ (FL x) (D.ν x)) D.Γ₀ D.σ₀ := by
      have hfin0 : D.σ₀ D.Γ₀ < ⊤ := by
        have := D.finite_σ₀; rw [← Measure.restrict_apply_univ]; exact measure_lt_top _ _
      exact (integrableOn_const (C := (fE rL / zStar) * (V₀ + δ) ^ ((3 : ℝ) / 2)) (hs := hfin0.ne)).congr_fun
        (fun x hx => (hFL_Γ₀ x hx).symm) D.measurableSet_Γ₀
    have hInt_FR_Γ₁ : IntegrableOn (fun x => inner ℝ (FR x) (D.ν x)) D.Γ₁ D.σ₁ := by
      have hfin1 : D.σ₁ D.Γ₁ < ⊤ := by
        have := D.finite_σ₁; rw [← Measure.restrict_apply_univ]; exact measure_lt_top _ _
      exact (integrableOn_const (C := (fE rR / (G.d - zStar)) * (V + V₀ + δ) ^ ((3 : ℝ) / 2)) (hs := hfin1.ne)).congr_fun
        (fun x hx => (hFR_Γ₁ x hx).symm) D.measurableSet_Γ₁
    -- Integrability on `midPlane`: `FL` and `FR` are continuous on `{x ∈ closure D.Ω | x 2 = zStar}` (compact!),
    -- and `SP.σmid SP.midPlane < ⊤`, so both fluxes on `SP.midPlane` are `IntegrableOn`!
    have hKmid_compact : IsCompact {x ∈ closure D.Ω | x 2 = zStar} :=
      D.isCompact_closure_Ω.of_isClosed_subset
        (isClosed_closure.inter (isClosed_eq (EuclideanSpace.proj 2).continuous continuous_const))
        (fun _ h => h.1)
    have hmid_sub_K : SP.midPlane ⊆ {x ∈ closure D.Ω | x 2 = zStar} := fun x hx =>
      ⟨subset_closure (SP.midPlane_sub hx), SP.midPlane_z x hx⟩
    have hInt_FL_mid : IntegrableOn (fun x => inner ℝ (FL x) (e3 2)) SP.midPlane SP.σmid := by
      have hηL_mid : ContinuousOn ηL {x ∈ closure D.Ω | x 2 = zStar} :=
        (continuousOn_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousOn).add continuousOn_const
      have hWL_mid : ContinuousOn WL {x ∈ closure D.Ω | x 2 = zStar} :=
        continuousOn_const.mul ((hηL_mid.rpow_const fun y (hy : y ∈ {x ∈ closure D.Ω | x 2 = zStar}) =>
          Or.inl (by change zStar - y 2 + δL ≠ 0; linarith [hy.2])).sub continuousOn_const)
      have hFL_mid : ContinuousOn FL {x ∈ closure D.Ω | x 2 = zStar} := by
        have hsubK : {x ∈ closure D.Ω | x 2 = zStar} ⊆ closure D.Ω := fun _ h => h.1
        have h1 : ContinuousOn (fun y => (φt y + δ) ^ ((1 : ℝ) / 2)) {x ∈ closure D.Ω | x 2 = zStar} :=
          (((F.contOn_φ.mono hsubK).add continuousOn_const).add continuousOn_const).rpow_const
            (fun y (hy : y ∈ {x ∈ closure D.Ω | x 2 = zStar}) => Or.inl (hpos_cl y hy.1).ne')
        have h2 : ContinuousOn (fun y => (φt y + δ) ^ ((3 : ℝ) / 2)) {x ∈ closure D.Ω | x 2 = zStar} :=
          (((F.contOn_φ.mono hsubK).add continuousOn_const).add continuousOn_const).rpow_const
            (fun y (hy : y ∈ {x ∈ closure D.Ω | x 2 = zStar}) => Or.inl (hpos_cl y hy.1).ne')
        exact ((hWL_mid.mul (continuousOn_const.mul h1)).smul (F.contOn_grad_φ.mono hsubK)).sub
          (h2.smul ((continuousOn_const.mul (hηL_mid.rpow_const fun y (hy : y ∈ {x ∈ closure D.Ω | x 2 = zStar}) =>
            Or.inl (by change zStar - y 2 + δL ≠ 0; linarith [hy.2]))).smul continuousOn_const)) |>.sub
          ((((continuousOn_const.mul hWL_mid).mul h2).div hηL_mid fun y (hy : y ∈ {x ∈ closure D.Ω | x 2 = zStar}) =>
            by change zStar - y 2 + δL ≠ 0; linarith [hy.2]).smul continuousOn_const)
      have hc_in : ContinuousOn (fun x => inner ℝ (FL x) (e3 2)) {x ∈ closure D.Ω | x 2 = zStar} :=
        hFL_mid.inner continuousOn_const
      rcases hKmid_compact.exists_bound_of_continuousOn hc_in with ⟨M, hM⟩
      refine (integrableOn_const (C := M) (hs := hmid_fin.ne)).mono' ((hc_in.mono hmid_sub_K).aestronglyMeasurable hmid_meas) ?_
      filter_upwards [ae_restrict_mem hmid_meas] with x hx
      exact hM x (hmid_sub_K hx)
    have hInt_FR_mid : IntegrableOn (fun x => inner ℝ (FR x) (-(e3 2))) SP.midPlane SP.σmid := by
      have hηR_mid : ContinuousOn ηR {x ∈ closure D.Ω | x 2 = zStar} :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousOn.sub continuousOn_const).add continuousOn_const
      have hWR_mid : ContinuousOn WR {x ∈ closure D.Ω | x 2 = zStar} :=
        continuousOn_const.mul ((hηR_mid.rpow_const fun y (hy : y ∈ {x ∈ closure D.Ω | x 2 = zStar}) =>
          Or.inl (by change y 2 - zStar + δR ≠ 0; linarith [hy.2])).sub continuousOn_const)
      have hFR_mid : ContinuousOn FR {x ∈ closure D.Ω | x 2 = zStar} := by
        have hsubK : {x ∈ closure D.Ω | x 2 = zStar} ⊆ closure D.Ω := fun _ h => h.1
        have h1 : ContinuousOn (fun y => (φt y + δ) ^ ((1 : ℝ) / 2)) {x ∈ closure D.Ω | x 2 = zStar} :=
          (((F.contOn_φ.mono hsubK).add continuousOn_const).add continuousOn_const).rpow_const
            (fun y (hy : y ∈ {x ∈ closure D.Ω | x 2 = zStar}) => Or.inl (hpos_cl y hy.1).ne')
        have h2 : ContinuousOn (fun y => (φt y + δ) ^ ((3 : ℝ) / 2)) {x ∈ closure D.Ω | x 2 = zStar} :=
          (((F.contOn_φ.mono hsubK).add continuousOn_const).add continuousOn_const).rpow_const
            (fun y (hy : y ∈ {x ∈ closure D.Ω | x 2 = zStar}) => Or.inl (hpos_cl y hy.1).ne')
        exact ((hWR_mid.mul (continuousOn_const.mul h1)).smul (F.contOn_grad_φ.mono hsubK)).sub
          (h2.smul (((continuousOn_const.mul (hηR_mid.rpow_const fun y (hy : y ∈ {x ∈ closure D.Ω | x 2 = zStar}) =>
            Or.inl (by change y 2 - zStar + δR ≠ 0; linarith [hy.2]))).neg).smul continuousOn_const)) |>.sub
          ((((continuousOn_const.mul hWR_mid).mul h2).div hηR_mid fun y (hy : y ∈ {x ∈ closure D.Ω | x 2 = zStar}) =>
            by change y 2 - zStar + δR ≠ 0; linarith [hy.2]).smul continuousOn_const)
      have hc_in : ContinuousOn (fun x => inner ℝ (FR x) (-(e3 2))) {x ∈ closure D.Ω | x 2 = zStar} :=
        hFR_mid.inner continuousOn_const
      rcases hKmid_compact.exists_bound_of_continuousOn hc_in with ⟨M, hM⟩
      refine (integrableOn_const (C := M) (hs := hmid_fin.ne)).mono' ((hc_in.mono hmid_sub_K).aestronglyMeasurable hmid_meas) ?_
      filter_upwards [ae_restrict_mem hmid_meas] with x hx
      exact hM x (hmid_sub_K hx)
    -- Apply `SP.gauss_green_L` and `SP.gauss_green_R`, add, and drop nonnegative terms!
    have hGL := SP.gauss_green_L FL hFL_cd hFL_cont hInt_divFL hInt_FL_Γ₀ hInt_FL_mid hFL_ΓN
    have hGR := SP.gauss_green_R FR hFR_cd hFR_cont hInt_divFR hInt_FR_Γ₁ hInt_FR_mid hFR_ΓN
    have hΓ₀_eq : ∫ x in D.Γ₀, inner ℝ (FL x) (D.ν x) ∂D.σ₀ =
        (fE rL / zStar) * (V₀ + δ) ^ ((3 : ℝ) / 2) * G.A := by
      rw [setIntegral_congr_fun D.measurableSet_Γ₀ hFL_Γ₀, setIntegral_const, smul_eq_mul,
        Measure.real_def, SP.area_Γ₀, mul_comm]
    have hΓ₁_eq : ∫ x in D.Γ₁, inner ℝ (FR x) (D.ν x) ∂D.σ₁ =
        (fE rR / (G.d - zStar)) * (V + V₀ + δ) ^ ((3 : ℝ) / 2) * G.A := by
      rw [setIntegral_congr_fun D.measurableSet_Γ₁ hFR_Γ₁, setIntegral_const, smul_eq_mul,
        Measure.real_def, SP.area_Γ₁, mul_comm]
    have hmid_le0 :
        (∫ x in SP.midPlane, inner ℝ (FL x) (e3 2) ∂SP.σmid) +
        (∫ x in SP.midPlane, inner ℝ (FR x) (-(e3 2)) ∂SP.σmid) ≤ 0 := by
      rw [← integral_add hInt_FL_mid hInt_FR_mid, setIntegral_congr_fun hmid_meas hmid_sum]
      refine setIntegral_nonpos hmid_meas fun x hx => ?_
      have hcoeff_le : fB rL / zStar + fB rR / (G.d - zStar) ≤ 0 := by
        have h1 := div_nonpos_of_nonpos_of_nonneg hmatch G.hd.le
        have heq : (fB rL / (zStar / G.d) + fB rR / (1 - zStar / G.d)) / G.d =
            fB rL / zStar + fB rR / (G.d - zStar) := by
          have hd_ne : G.d ≠ 0 := G.hd.ne'
          have hz_ne : zStar ≠ 0 := hzL.ne'
          have hdz_ne : G.d - zStar ≠ 0 := hzR.ne'
          have h1m_ne : 1 - zStar / G.d ≠ 0 := by
            intro h; apply hdz_ne; have := (sub_eq_zero.mp h).symm; rw [div_eq_one_iff_eq hd_ne] at this; linarith
          field_simp
        rwa [heq] at h1
      exact mul_nonpos_of_nonpos_of_nonneg hcoeff_le
        (Real.rpow_nonneg (hpos_cl x (subset_closure (SP.midPlane_sub hx))).le _)
    have hbulkL_le : ∫ x in SP.ΩL, (3 / 2 : ℝ) * (W x * Real.sqrt (φt x) * laplacian3 F.φ x) ≤
        ∫ x in SP.ΩL, div3 FL x := by
      refine setIntegral_mono_on (hInt_bulk.mono_set hΩL_sub) hInt_divFL hΩL_open.measurableSet fun x hx => ?_
      rw [hdiv_FL x hx]
      have hx2_lt : x 2 < zStar := by rw [SP.ΩL_eq] at hx; exact hx.2
      have hW_eq : W x = WL x := by
        dsimp only [W, WL, ηL]; split_ifs with h
        · rfl
        · exact (h hx2_lt.le).elim
      rw [hW_eq]
      have hWL_nn : 0 ≤ WL x := by rw [← hW_eq]; exact hW_nonneg x (subset_closure (hΩL_sub hx))
      have hsq_le : Real.sqrt (φt x) ≤ (φt x + δ) ^ ((1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow (hpot_nn x (subset_closure (hΩL_sub hx))) (by linarith) (by norm_num)
      have hlap := hlap_nn x (hΩL_sub hx)
      have hgrad_nn : 0 ≤ (4 / 3 : ℝ) * (ηL x) ^ 2 *
          ‖grad3 (fun y => (φt y + δ) ^ ((3 : ℝ) / 4) / ηL y) x‖ ^ 2 := by positivity
      have h1 : (3 / 2 : ℝ) * Real.sqrt (φt x) * laplacian3 F.φ x ≤
          (3 / 2 : ℝ) * (φt x + δ) ^ ((1 : ℝ) / 2) * laplacian3 F.φ x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by norm_num)) hlap
      have h2 := mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg h1 hgrad_nn) hWL_nn
      linarith
    have hbulkR_le : ∫ x in SP.ΩR, (3 / 2 : ℝ) * (W x * Real.sqrt (φt x) * laplacian3 F.φ x) ≤
        ∫ x in SP.ΩR, div3 FR x := by
      refine setIntegral_mono_on (hInt_bulk.mono_set hΩR_sub) hInt_divFR hΩR_open.measurableSet fun x hx => ?_
      rw [hdiv_FR x hx]
      have hx2_gt : zStar < x 2 := by rw [SP.ΩR_eq] at hx; exact hx.2
      have hW_eq : W x = WR x := by
        dsimp only [W, WR, ηR]; split_ifs with h
        · linarith
        · rfl
      rw [hW_eq]
      have hWR_nn : 0 ≤ WR x := by rw [← hW_eq]; exact hW_nonneg x (subset_closure (hΩR_sub hx))
      have hsq_le : Real.sqrt (φt x) ≤ (φt x + δ) ^ ((1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow (hpot_nn x (subset_closure (hΩR_sub hx))) (by linarith) (by norm_num)
      have hlap := hlap_nn x (hΩR_sub hx)
      have hgrad_nn : 0 ≤ (4 / 3 : ℝ) * (ηR x) ^ 2 *
          ‖grad3 (fun y => (φt y + δ) ^ ((3 : ℝ) / 4) / ηR y) x‖ ^ 2 := by positivity
      have h1 : (3 / 2 : ℝ) * Real.sqrt (φt x) * laplacian3 F.φ x ≤
          (3 / 2 : ℝ) * (φt x + δ) ^ ((1 : ℝ) / 2) * laplacian3 F.φ x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by norm_num)) hlap
      have h2 := mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg h1 hgrad_nn) hWR_nn
      linarith
    rw [SP.vol_split _ hInt_bulk]
    linarith [hbulkL_le, hbulkR_le, hGL, hGR, hΓ₀_eq, hΓ₁_eq, hmid_le0]
  -- Pass `δ ↓ 0` in `hbulk_delta`!
  have hbulk_0 :
      ∫ x in D.Ω, (3 / 2 : ℝ) * (W x * Real.sqrt (φt x) * laplacian3 F.φ x) ≤
        (fE rL / zStar) * V₀ ^ ((3 : ℝ) / 2) * G.A +
        (fE rR / (G.d - zStar)) * (V + V₀) ^ ((3 : ℝ) / 2) * G.A := by
    have hlim : Tendsto (fun δ : ℝ =>
        (fE rL / zStar) * (V₀ + δ) ^ ((3 : ℝ) / 2) * G.A +
        (fE rR / (G.d - zStar)) * (V + V₀ + δ) ^ ((3 : ℝ) / 2) * G.A) (𝓝[>] 0)
        (𝓝 ((fE rL / zStar) * V₀ ^ ((3 : ℝ) / 2) * G.A +
          (fE rR / (G.d - zStar)) * (V + V₀) ^ ((3 : ℝ) / 2) * G.A)) := by
      have h1 : Tendsto (fun δ : ℝ => (V₀ + δ) ^ ((3 : ℝ) / 2)) (𝓝[>] 0) (𝓝 ((V₀ + 0) ^ ((3 : ℝ) / 2))) :=
        (((Real.continuous_rpow_const (by norm_num)).continuousAt.comp
          (continuousAt_const.add continuousAt_id)).tendsto).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have h2 : Tendsto (fun δ : ℝ => (V + V₀ + δ) ^ ((3 : ℝ) / 2)) (𝓝[>] 0) (𝓝 ((V + V₀ + 0) ^ ((3 : ℝ) / 2))) :=
        (((Real.continuous_rpow_const (by norm_num)).continuousAt.comp
          (continuousAt_const.add continuousAt_id)).tendsto).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simp only [add_zero] at h1 h2
      exact ((tendsto_const_nhds.mul h1).mul_const G.A).add ((tendsto_const_nhds.mul h2).mul_const G.A)
    have : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => hbulk_delta δ hδ)
  exact ⟨hInt_bulk, hbulk_0⟩

/-- Exact 1D integral and integrability of the sliced weight `gW` on `[0, 1]`. -/
private lemma thm_5b_gW_integral {d zStar rL rR : ℝ}
    (hd : 0 < d) (hzL : 0 < zStar) (hzLt : zStar < d) (hrL : 0 < rL) (hrR : 0 < rR) :
    let δL : ℝ := rL * zStar
    let δR : ℝ := rR * (d - zStar)
    let lamL : ℝ := (δL ^ (-(1 : ℝ) / 3) - (zStar + δL) ^ (-(1 : ℝ) / 3))⁻¹
    let lamR : ℝ := (δR ^ (-(1 : ℝ) / 3) - (d - zStar + δR) ^ (-(1 : ℝ) / 3))⁻¹
    let gW : ℝ → ℝ := fun t =>
      if t * d ≤ zStar
      then lamL * ((zStar - t * d + δL) ^ (-(1 : ℝ) / 3) - (zStar + δL) ^ (-(1 : ℝ) / 3))
      else lamR * ((t * d - zStar + δR) ^ (-(1 : ℝ) / 3) - (d - zStar + δR) ^ (-(1 : ℝ) / 3))
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ gW t) ∧
    d * (∫ t in (0 : ℝ)..1, gW t) = fI rL * zStar + fI rR * (d - zStar) ∧
    IntervalIntegrable gW volume 0 1 := by
  intro δL δR lamL lamR gW
  have hzR : 0 < d - zStar := sub_pos.mpr hzLt
  have hδL : 0 < δL := mul_pos hrL hzL
  have hδR : 0 < δR := mul_pos hrR hzR
  have hdenL : 0 < δL ^ (-(1 : ℝ) / 3) - (zStar + δL) ^ (-(1 : ℝ) / 3) := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hδL.le,
      Real.rpow_neg (by linarith : (0 : ℝ) ≤ zStar + δL)]
    have hlt : δL ^ ((1 : ℝ) / 3) < (zStar + δL) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow hδL.le (by linarith) (by norm_num)
    have := inv_strictAnti₀ (Real.rpow_pos_of_pos hδL _) hlt
    linarith
  have hdenR : 0 < δR ^ (-(1 : ℝ) / 3) - (d - zStar + δR) ^ (-(1 : ℝ) / 3) := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hδR.le,
      Real.rpow_neg (by linarith : (0 : ℝ) ≤ d - zStar + δR)]
    have hlt : δR ^ ((1 : ℝ) / 3) < (d - zStar + δR) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow hδR.le (by linarith) (by norm_num)
    have := inv_strictAnti₀ (Real.rpow_pos_of_pos hδR _) hlt
    linarith
  have hlamL : 0 < lamL := inv_pos.mpr hdenL
  have hlamR : 0 < lamR := inv_pos.mpr hdenR
  have ⟨_, _, hIL⟩ := thm_5b_scale_identities zStar rL hzL hrL
  have ⟨_, _, hIR⟩ := thm_5b_scale_identities (d - zStar) rR hzR hrR
  change ∫ z in (0 : ℝ)..zStar, lamL * ((z + δL) ^ (-(1 : ℝ) / 3) - (zStar + δL) ^ (-(1 : ℝ) / 3)) = fI rL * zStar at hIL
  change ∫ z in (0 : ℝ)..(d - zStar), lamR * ((z + δR) ^ (-(1 : ℝ) / 3) - (d - zStar + δR) ^ (-(1 : ℝ) / 3)) = fI rR * (d - zStar) at hIR
  have hgW_nn : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ gW t := fun t ht => by
    dsimp only [gW]
    split_ifs with hle
    · have h1 : 0 < zStar - t * d + δL := by linarith
      have h2 : zStar - t * d + δL ≤ zStar + δL := by nlinarith [ht.1, hd]
      refine mul_nonneg hlamL.le ?_
      rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg h1.le,
        Real.rpow_neg (by linarith : (0 : ℝ) ≤ zStar + δL)]
      have hle_p : (zStar - t * d + δL) ^ ((1 : ℝ) / 3) ≤ (zStar + δL) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow h1.le h2 (by norm_num)
      have := inv_anti₀ (Real.rpow_pos_of_pos h1 _) hle_p
      linarith
    · push Not at hle
      have h1 : 0 < t * d - zStar + δR := by linarith
      have h2 : t * d - zStar + δR ≤ d - zStar + δR := by nlinarith [ht.2, hd]
      refine mul_nonneg hlamR.le ?_
      rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg h1.le,
        Real.rpow_neg (by linarith : (0 : ℝ) ≤ d - zStar + δR)]
      have hle_p : (t * d - zStar + δR) ^ ((1 : ℝ) / 3) ≤ (d - zStar + δR) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow h1.le h2 (by norm_num)
      have := inv_anti₀ (Real.rpow_pos_of_pos h1 _) hle_p
      linarith
  set sStar : ℝ := zStar / d
  have hs0 : 0 < sStar := div_pos hzL hd
  have hs1 : sStar < 1 := (div_lt_one hd).mpr hzLt
  have hL_cont : ContinuousOn (fun t : ℝ =>
      lamL * ((zStar - t * d + δL) ^ (-(1 : ℝ) / 3) - (zStar + δL) ^ (-(1 : ℝ) / 3)))
      (Set.Icc 0 sStar) :=
    continuousOn_const.mul (((((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).add
      continuousOn_const).rpow_const fun t (ht : t ∈ Set.Icc (0 : ℝ) sStar) => Or.inl (by
        change zStar - t * d + δL ≠ 0
        have : t * d ≤ zStar := (le_div_iff₀ hd).mp ht.2
        linarith)).sub continuousOn_const))
  have hR_cont : ContinuousOn (fun t : ℝ =>
      lamR * ((t * d - zStar + δR) ^ (-(1 : ℝ) / 3) - (d - zStar + δR) ^ (-(1 : ℝ) / 3)))
      (Set.Icc sStar 1) :=
    continuousOn_const.mul (((((continuousOn_id.mul continuousOn_const).sub continuousOn_const).add
      continuousOn_const).rpow_const fun t (ht : t ∈ Set.Icc sStar 1) => Or.inl (by
        change t * d - zStar + δR ≠ 0
        have : zStar ≤ t * d := (div_le_iff₀ hd).mp ht.1
        linarith)).sub continuousOn_const)
  have hL_int : IntervalIntegrable gW volume 0 sStar := by
    refine (hL_cont.intervalIntegrable_of_Icc hs0.le).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hs0.le] at ht
    have hle : t * d ≤ zStar := (le_div_iff₀ hd).mp ht.2
    dsimp only [gW]; split_ifs
    rfl
  have hR_int : IntervalIntegrable gW volume sStar 1 := by
    refine (hR_cont.intervalIntegrable_of_Icc hs1.le).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hs1.le] at ht
    have hgt : zStar < t * d := (div_lt_iff₀ hd).mp ht.1
    dsimp only [gW]; split_ifs with h
    · linarith
    · rfl
  have h_all_int : IntervalIntegrable gW volume 0 1 := hL_int.trans hR_int
  have hL_val : d * ∫ t in (0 : ℝ)..sStar, gW t = fI rL * zStar := by
    have h1 : ∫ t in (0 : ℝ)..sStar, gW t =
        ∫ t in (0 : ℝ)..sStar, lamL * ((zStar - t * d + δL) ^ (-(1 : ℝ) / 3) - (zStar + δL) ^ (-(1 : ℝ) / 3)) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [Set.uIoc_of_le hs0.le] at ht
      have hle : t * d ≤ zStar := (le_div_iff₀ hd).mp ht.2
      dsimp only [gW]; split_ifs
      rfl
    rw [h1]
    have hsub := intervalIntegral.integral_comp_mul_right
      (fun u : ℝ => lamL * ((zStar - u + δL) ^ (-(1 : ℝ) / 3) - (zStar + δL) ^ (-(1 : ℝ) / 3)))
      (a := 0) (b := sStar) hd.ne'
    simp only [zero_mul, smul_eq_mul] at hsub
    have hsd : sStar * d = zStar := div_mul_cancel₀ zStar hd.ne'
    rw [hsd] at hsub
    have hrev := intervalIntegral.integral_comp_sub_left
      (fun w : ℝ => lamL * ((w + δL) ^ (-(1 : ℝ) / 3) - (zStar + δL) ^ (-(1 : ℝ) / 3)))
      zStar (a := 0) (b := zStar)
    simp only [sub_zero, sub_self] at hrev
    rw [hsub, hrev, hIL]
    field_simp [hd.ne']
  have hR_val : d * ∫ t in sStar..1, gW t = fI rR * (d - zStar) := by
    have h1 : ∫ t in sStar..1, gW t =
        ∫ t in sStar..1, lamR * ((t * d - zStar + δR) ^ (-(1 : ℝ) / 3) - (d - zStar + δR) ^ (-(1 : ℝ) / 3)) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [Set.uIoc_of_le hs1.le] at ht
      have hgt : zStar < t * d := (div_lt_iff₀ hd).mp ht.1
      dsimp only [gW]; split_ifs with h
      · linarith
      · rfl
    rw [h1]
    have hsub := intervalIntegral.integral_comp_mul_right
      (fun u : ℝ => lamR * ((u - zStar + δR) ^ (-(1 : ℝ) / 3) - (d - zStar + δR) ^ (-(1 : ℝ) / 3)))
      (a := sStar) (b := 1) hd.ne'
    simp only [one_mul, smul_eq_mul] at hsub
    have hsd : sStar * d = zStar := div_mul_cancel₀ zStar hd.ne'
    rw [hsd] at hsub
    have hshift := intervalIntegral.integral_comp_sub_right
      (fun w : ℝ => lamR * ((w + δR) ^ (-(1 : ℝ) / 3) - (d - zStar + δR) ^ (-(1 : ℝ) / 3)))
      zStar (a := zStar) (b := d)
    simp only [sub_self] at hshift
    rw [hsub, hshift, hIR]
    field_simp [hd.ne']
  rw [← intervalIntegral.integral_add_adjacent_intervals hL_int hR_int, mul_add, hL_val, hR_val]
  exact ⟨hgW_nn, rfl, h_all_int⟩

/-- Theorem 5(b)(ii) (`eq:thm5b-opt`): Optimized two-sided planar Bursian–Jaffé ceiling. -/
theorem thm_5b_optimized_family (D : DiodeDomain) {ε₀ e m V V₀ : ℝ}
    (H : VacuumPotential D ε₀) (G : PlanarGeometry D H) (C : CoareaSlicing D H)
    (F : InjectedKineticFlow D ε₀ e m V V₀)
    {zStar rL rR : ℝ} (SP : SplitPlanarGreen D H G zStar)
    (hmid_meas : MeasurableSet SP.midPlane) (hmid_fin : SP.σmid SP.midPlane < ⊤)
    (hrL : 0 < rL) (hrR : 0 < rR)
    (hmatch : fB rL / (zStar / G.d) + fB rR / (1 - zStar / G.d) ≤ 0) :
    F.I ≤ ε₀ * Real.sqrt (2 * e / m) * (G.A / G.d ^ 2) *
      (((fE rL / (zStar / G.d)) * V₀ ^ ((3 : ℝ) / 2) +
        (fE rR / (1 - zStar / G.d)) * (V + V₀) ^ ((3 : ℝ) / 2)) /
        ((3 / 2 : ℝ) * (fI rL * (zStar / G.d) + fI rR * (1 - zStar / G.d)))) := by
  have hzL : 0 < zStar := SP.hzStar_pos
  have hzR : 0 < G.d - zStar := sub_pos.mpr SP.hzStar_lt
  have hJ_bd := thm_5b_J_bound D F
  let δL : ℝ := rL * zStar
  let δR : ℝ := rR * (G.d - zStar)
  let lamL : ℝ := (δL ^ (-(1 : ℝ) / 3) - (zStar + δL) ^ (-(1 : ℝ) / 3))⁻¹
  let lamR : ℝ := (δR ^ (-(1 : ℝ) / 3) - (G.d - zStar + δR) ^ (-(1 : ℝ) / 3))⁻¹
  let W : Point3 → ℝ := fun x =>
    if x 2 ≤ zStar
    then lamL * ((zStar - x 2 + δL) ^ (-(1 : ℝ) / 3) - (zStar + δL) ^ (-(1 : ℝ) / 3))
    else lamR * ((x 2 - zStar + δR) ^ (-(1 : ℝ) / 3) - (G.d - zStar + δR) ^ (-(1 : ℝ) / 3))
  let gW : ℝ → ℝ := fun t =>
    if t * G.d ≤ zStar
    then lamL * ((zStar - t * G.d + δL) ^ (-(1 : ℝ) / 3) - (zStar + δL) ^ (-(1 : ℝ) / 3))
    else lamR * ((t * G.d - zStar + δR) ^ (-(1 : ℝ) / 3) - (G.d - zStar + δR) ^ (-(1 : ℝ) / 3))
  let φt : Point3 → ℝ := fun x => F.φ x + V₀
  have ⟨hW_nonneg, hW_cont⟩ := thm_5b_spliced_weight_props D H G hzL hzR hrL hrR
  have ⟨hInt_bulk, hbulk_0⟩ := thm_5b_bulk_bound D H G F SP hmid_meas hmid_fin hrL hrR hmatch
  have ⟨hgW_nn, hgW_val, hgW_int⟩ := thm_5b_gW_integral G.hd hzL SP.hzStar_lt hrL hrR
  change G.d * ∫ t in (0 : ℝ)..1, gW t = fI rL * zStar + fI rR * (G.d - zStar) at hgW_val
  have hgW_eq : ∀ x ∈ D.Ω, gW (H.h x) = W x := fun x hx => by
    dsimp only [gW, W]
    rw [G.h_eq_z x (subset_closure hx), div_mul_cancel₀ _ G.hd.ne']
  have hInt_WJ : IntegrableOn (fun x => gW (H.h x) * ‖F.J x‖) D.Ω volume := by
    have hc : ContinuousOn (fun x => W x * ‖F.J x‖) (closure D.Ω) := hW_cont.mul F.contOn_J.norm
    exact ((hc.integrableOn_compact D.isCompact_closure_Ω).mono_set subset_closure).congr_fun
      (fun x hx => by rw [hgW_eq x hx]) D.isOpen_Ω.measurableSet
  have hslice := planar_coarea_weight_ge D H G C F.contDiff_J F.contOn_J F.div_J F.J_ΓN
    F.int_J_Γ₁ F.I_eq hgW_nn hgW_int hInt_WJ
  change F.I * G.d * ∫ t in (0 : ℝ)..1, gW t ≤ ∫ x in D.Ω, gW (H.h x) * ‖F.J x‖ at hslice
  have hWJ_le : ∫ x in D.Ω, gW (H.h x) * ‖F.J x‖ ≤
      ε₀ * Real.sqrt (2 * e / m) * ∫ x in D.Ω, W x * Real.sqrt (φt x) * laplacian3 F.φ x := by
    have hInt_base : IntegrableOn (fun x => W x * Real.sqrt (φt x) * laplacian3 F.φ x) D.Ω volume :=
      IntegrableOn.congr_fun (hInt_bulk.const_mul (2 / 3 : ℝ)) (fun x _ => by ring) D.isOpen_Ω.measurableSet
    rw [← integral_const_mul]
    refine setIntegral_mono_on hInt_WJ (hInt_base.const_mul _) D.isOpen_Ω.measurableSet fun x hx => ?_
    rw [hgW_eq x hx]
    calc W x * ‖F.J x‖
        ≤ W x * (ε₀ * Real.sqrt (2 * e / m) * Real.sqrt (φt x) * laplacian3 F.φ x) :=
          mul_le_mul_of_nonneg_left (hJ_bd x hx) (hW_nonneg x (subset_closure hx))
      _ = ε₀ * Real.sqrt (2 * e / m) * (W x * Real.sqrt (φt x) * laplacian3 F.φ x) := by ring
  -- Combine `hslice`, `hWJ_le`, and `hbulk_0` into `eq:thm5b-opt`!
  have hconst_pos : 0 < ε₀ * Real.sqrt (2 * e / m) := by
    have := F.hε₀; have := F.he; have := F.hm; positivity
  have hbulk_eq : ∫ x in D.Ω, (3 / 2 : ℝ) * (W x * Real.sqrt (φt x) * laplacian3 F.φ x) =
      (3 / 2 : ℝ) * ∫ x in D.Ω, W x * Real.sqrt (φt x) * laplacian3 F.φ x :=
    integral_const_mul _ _
  rw [hbulk_eq] at hbulk_0
  have hcomb : (3 / 2 : ℝ) * (F.I * (fI rL * zStar + fI rR * (G.d - zStar))) ≤
      ε₀ * Real.sqrt (2 * e / m) *
        ((fE rL / zStar) * V₀ ^ ((3 : ℝ) / 2) * G.A +
          (fE rR / (G.d - zStar)) * (V + V₀) ^ ((3 : ℝ) / 2) * G.A) := by
    have h1 : F.I * (fI rL * zStar + fI rR * (G.d - zStar)) ≤
        ε₀ * Real.sqrt (2 * e / m) * ∫ x in D.Ω, W x * Real.sqrt (φt x) * laplacian3 F.φ x := by
      have hmul_s : F.I * (G.d * ∫ t in (0 : ℝ)..1, gW t) ≤ ∫ x in D.Ω, gW (H.h x) * ‖F.J x‖ := by
        rw [← mul_assoc]; exact hslice
      rw [hgW_val] at hmul_s
      exact le_trans hmul_s hWJ_le
    have h2 := mul_le_mul_of_nonneg_left hbulk_0 hconst_pos.le
    nlinarith
  have hden_pos : 0 < (3 / 2 : ℝ) * (fI rL * (zStar / G.d) + fI rR * (1 - zStar / G.d)) := by
    have hfL := fI_pos hrL
    have hfR := fI_pos hrR
    have hs1 : 0 < zStar / G.d := div_pos hzL G.hd
    have hs2 : 0 < 1 - zStar / G.d := sub_pos.mpr ((div_lt_one G.hd).mpr SP.hzStar_lt)
    positivity
  have hden_scaled : 0 < (3 / 2 : ℝ) * (fI rL * zStar + fI rR * (G.d - zStar)) := by
    have hfL := fI_pos hrL; have hfR := fI_pos hrR; positivity
  have hcomb' : F.I * ((3 / 2 : ℝ) * (fI rL * zStar + fI rR * (G.d - zStar))) ≤
      ε₀ * Real.sqrt (2 * e / m) *
        ((fE rL / zStar) * V₀ ^ ((3 : ℝ) / 2) * G.A +
          (fE rR / (G.d - zStar)) * (V + V₀) ^ ((3 : ℝ) / 2) * G.A) := by
    rw [← mul_assoc, mul_comm F.I (3 / 2 : ℝ), mul_assoc]; exact hcomb
  have hdiv := (le_div_iff₀ hden_scaled).mpr hcomb'
  refine le_trans hdiv (le_of_eq ?_)
  have hd_ne : G.d ≠ 0 := G.hd.ne'
  have hz_ne : zStar ≠ 0 := hzL.ne'
  have hdz_ne : G.d - zStar ≠ 0 := hzR.ne'
  have h1m_ne : 1 - zStar / G.d ≠ 0 := by
    intro h; apply hdz_ne; have := (sub_eq_zero.mp h).symm; rw [div_eq_one_iff_eq hd_ne] at this; linarith
  have hden_ne : fI rL * (zStar / G.d) + fI rR * (1 - zStar / G.d) ≠ 0 := by
    have hfL := fI_pos hrL; have hfR := fI_pos hrR
    have hs1 : 0 < zStar / G.d := div_pos hzL G.hd
    have hs2 : 0 < 1 - zStar / G.d := sub_pos.mpr ((div_lt_one G.hd).mpr SP.hzStar_lt)
    positivity
  have hden_s_ne : fI rL * zStar + fI rR * (G.d - zStar) ≠ 0 := by
    have hfL := fI_pos hrL; have hfR := fI_pos hrR; positivity
  field_simp

/-- Theorem 5(b)(i) (`eq:thm5b-closed`): Closed-form universal 3D planar Bursian–Jaffé ceiling
`I ≤ (1369/1440) ε₀ √(2e/m) (A/d²) (V₀^(3/4) + (V + V₀)^(3/4))²`,
and grounded drift ceiling `I ≤ (1369/160) I_CL(V₀)` at `V = 0`. -/
theorem thm_5b_universal_ceiling (D : DiodeDomain) {ε₀ e m V V₀ : ℝ}
    (H : VacuumPotential D ε₀) (G : PlanarGeometry D H) (C : CoareaSlicing D H)
    (F : InjectedKineticFlow D ε₀ e m V V₀)
    (hSplit :
      let zStar : ℝ := G.d * (V₀ ^ ((3 : ℝ) / 4) / (V₀ ^ ((3 : ℝ) / 4) + (V + V₀) ^ ((3 : ℝ) / 4)))
      ∃ SP : SplitPlanarGreen D H G zStar,
        MeasurableSet SP.midPlane ∧ SP.σmid SP.midPlane < ⊤) :
    F.I ≤ (1369 / 1440 : ℝ) * ε₀ * Real.sqrt (2 * e / m) * (G.A / G.d ^ 2) *
      (V₀ ^ ((3 : ℝ) / 4) + (V + V₀) ^ ((3 : ℝ) / 4)) ^ 2 ∧
    (V = 0 → F.I ≤ (1369 / 160 : ℝ) * I_CL ε₀ e m V₀ G.d G.A) := by
  set a : ℝ := V₀ ^ ((3 : ℝ) / 4)
  set b : ℝ := (V + V₀) ^ ((3 : ℝ) / 4)
  have ha : 0 < a := Real.rpow_pos_of_pos F.hV₀ _
  have hb : 0 < b := Real.rpow_pos_of_pos (by linarith [F.hV, F.hV₀]) _
  have hab : 0 < a + b := add_pos ha hb
  set zStar : ℝ := G.d * (a / (a + b))
  rcases hSplit with ⟨SP, hmid_meas, hmid_fin⟩
  have hopt := thm_5b_optimized_family D H G C F SP hmid_meas hmid_fin
    (rL := 27 / 37) (rR := 27 / 37) (by norm_num) (by norm_num)
    (by rw [fB_27_37]; simp)
  rw [fE_27_37, fI_27_37] at hopt
  have hzs : zStar / G.d = a / (a + b) := by
    dsimp only [zStar]; field_simp [G.hd.ne']
  have h1m : 1 - zStar / G.d = b / (a + b) := by
    rw [hzs]; field_simp [hab.ne']; ring
  have ha2 : a ^ 2 = V₀ ^ ((3 : ℝ) / 2) := by
    dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul F.hV₀.le]; norm_num
  have hb2 : b ^ 2 = (V + V₀) ^ ((3 : ℝ) / 2) := by
    dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [F.hV, F.hV₀])]; norm_num
  have hmain : F.I ≤ (1369 / 1440 : ℝ) * ε₀ * Real.sqrt (2 * e / m) * (G.A / G.d ^ 2) * (a + b) ^ 2 := by
    rw [h1m, hzs, ← ha2, ← hb2] at hopt
    refine le_trans hopt (le_of_eq ?_)
    have hsum1 : a / (a + b) + b / (a + b) = 1 := by field_simp [hab.ne']
    have hden_eq : (3 / 2 : ℝ) * ((15 / 37 : ℝ) * (a / (a + b)) + (15 / 37 : ℝ) * (b / (a + b))) =
        45 / 74 := by
      have : (15 / 37 : ℝ) * (a / (a + b)) + (15 / 37 : ℝ) * (b / (a + b)) =
          (15 / 37 : ℝ) * (a / (a + b) + b / (a + b)) := by ring
      rw [this, hsum1]; norm_num
    rw [hden_eq]
    field_simp [ha.ne', hb.ne', hab.ne']; ring
  refine ⟨hmain, ?_⟩
  intro hV0
  subst hV0
  have hb_eq : b = a := by dsimp only [a, b]; rw [zero_add]
  rw [hb_eq] at hmain
  refine le_trans hmain (le_of_eq ?_)
  unfold I_CL J_CL
  have hsq : (a + a) ^ 2 = 4 * V₀ ^ ((3 : ℝ) / 2) := by
    rw [show (a + a) ^ 2 = 4 * a ^ 2 by ring, ha2]
  rw [hsq]
  ring

end SpaceChargeLaw
