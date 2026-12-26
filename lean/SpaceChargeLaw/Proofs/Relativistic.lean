-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpaceChargeLaw.Defs.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Relativistic Power-Law Envelope `c_p(ψ_V)` (Theorem 4 algebraic core)
-/

@[expose] public section

namespace SpaceChargeLaw

open Filter Topology

lemma relF_nonneg {ψ : ℝ} (hψ : 0 ≤ ψ) : 0 ≤ relF ψ := by
  unfold relF; positivity

lemma relF_pos {ψ : ℝ} (hψ : 0 < ψ) : 0 < relF ψ := by
  unfold relF; positivity

lemma relF_lt_one {ψ : ℝ} (hψ : 0 ≤ ψ) : relF ψ < 1 := by
  unfold relF
  have h1 : 0 < 1 + ψ := by linarith
  rw [div_lt_one h1]
  have hsq : ψ * (2 + ψ) < (1 + ψ) ^ 2 := by nlinarith
  calc Real.sqrt (ψ * (2 + ψ)) < Real.sqrt ((1 + ψ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
    _ = 1 + ψ := Real.sqrt_sq h1.le

lemma relF_strictMono : StrictMonoOn relF (Set.Ici (0 : ℝ)) := by
  intro a ha b hb hab
  unfold relF
  have ha1 : 0 < 1 + a := by linarith [Set.mem_Ici.mp ha]
  have hb1 : 0 < 1 + b := by linarith [Set.mem_Ici.mp hb]
  have hna : 0 ≤ Real.sqrt (a * (2 + a)) / (1 + a) := by positivity
  have hnb : 0 ≤ Real.sqrt (b * (2 + b)) / (1 + b) := by positivity
  have hsq : (Real.sqrt (a * (2 + a)) / (1 + a)) ^ 2 < (Real.sqrt (b * (2 + b)) / (1 + b)) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by nlinarith [Set.mem_Ici.mp ha]),
      Real.sq_sqrt (by nlinarith [Set.mem_Ici.mp hb])]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdiff : b * (2 + b) * (1 + a) ^ 2 - a * (2 + a) * (1 + b) ^ 2 =
        (b - a) * (2 + a + b) := by ring
    have hpos : 0 < (b - a) * (2 + a + b) := by
      have : 0 < b - a := by linarith
      have : 0 < 2 + a + b := by linarith [Set.mem_Ici.mp ha, Set.mem_Ici.mp hb]
      positivity
    linarith
  nlinarith

lemma relF_div_sqrt_le {ψ : ℝ} (hψ : 0 < ψ) :
    relF ψ / ψ ^ ((1 : ℝ) / 2) ≤ Real.sqrt 2 := by
  rw [← Real.sqrt_eq_rpow]
  unfold relF
  have h1 : 0 < 1 + ψ := by linarith
  have hsq_pos : 0 < Real.sqrt ψ := Real.sqrt_pos.mpr hψ
  rw [div_div, div_le_iff₀ (mul_pos h1 hsq_pos)]
  have hlhs : Real.sqrt (ψ * (2 + ψ)) = Real.sqrt ψ * Real.sqrt (2 + ψ) :=
    Real.sqrt_mul hψ.le (2 + ψ)
  rw [hlhs]
  have hle : Real.sqrt (2 + ψ) ≤ Real.sqrt 2 * (1 + ψ) := by
    have hsq : 2 + ψ ≤ 2 * (1 + ψ) ^ 2 := by nlinarith
    calc Real.sqrt (2 + ψ) ≤ Real.sqrt (2 * (1 + ψ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 2 * Real.sqrt ((1 + ψ) ^ 2) := Real.sqrt_mul zero_le_two _
      _ = Real.sqrt 2 * (1 + ψ) := by rw [Real.sqrt_sq h1.le]
  calc Real.sqrt ψ * Real.sqrt (2 + ψ)
      ≤ Real.sqrt ψ * (Real.sqrt 2 * (1 + ψ)) := mul_le_mul_of_nonneg_left hle hsq_pos.le
    _ = Real.sqrt 2 * ((1 + ψ) * Real.sqrt ψ) := by ring

lemma relPsiStar_pos {p ψV : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (hψV : 0 < ψV) :
    0 < relPsiStar p ψV := by
  unfold relPsiStar
  refine lt_min ?_ hψV
  have h4p : (8 : ℝ) < 4 / p := by
    rw [lt_div_iff₀ hp0]
    linarith
  have h9 : (9 : ℝ) < 1 + 4 / p := by linarith
  have h3 : (3 : ℝ) < Real.sqrt (1 + 4 / p) := by
    calc (3 : ℝ) = Real.sqrt 9 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ < Real.sqrt (1 + 4 / p) := Real.sqrt_lt_sqrt (by norm_num) h9
  linarith

lemma hasDerivAt_log_relF_div_rpow {p ψ : ℝ} (hψ : 0 < ψ) :
    HasDerivAt (fun t : ℝ => Real.log (relF t / t ^ p))
      ((1 - p * (1 + ψ) * (2 + ψ)) / (ψ * (1 + ψ) * (2 + ψ))) ψ := by
  have h1ψ : 0 < 1 + ψ := by linarith
  have h2ψ : 0 < 2 + ψ := by linarith
  have heq : (fun t : ℝ => Real.log (relF t / t ^ p)) =ᶠ[𝓝 ψ]
      fun t => ((1 / 2 : ℝ) - p) * Real.log t + (1 / 2 : ℝ) * Real.log (2 + t) - Real.log (1 + t) := by
    filter_upwards [Ioi_mem_nhds hψ] with t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have h1t : 0 < 1 + t := by linarith
    have h2t : 0 < 2 + t := by linarith
    unfold relF
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) h1t.ne',
      Real.log_sqrt (by positivity),
      Real.log_mul ht_pos.ne' h2t.ne',
      Real.log_rpow ht_pos]
    ring
  have hd1 : HasDerivAt (fun t : ℝ => ((1 / 2 : ℝ) - p) * Real.log t)
      (((1 / 2 : ℝ) - p) * ψ⁻¹) ψ :=
    (Real.hasDerivAt_log hψ.ne').const_mul _
  have hd2 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.log (2 + t))
      ((1 / 2 : ℝ) * (2 + ψ)⁻¹) ψ := by
    have hadd : HasDerivAt (fun t : ℝ => (2 : ℝ) + t) 1 ψ := by
      simpa using (hasDerivAt_id ψ).const_add (2 : ℝ)
    have hlog := hadd.log h2ψ.ne'
    simpa [one_div] using hlog.const_mul (1 / 2 : ℝ)
  have hd3 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) ((1 + ψ)⁻¹) ψ := by
    have hadd : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) 1 ψ := by
      simpa using (hasDerivAt_id ψ).const_add (1 : ℝ)
    simpa [one_div] using hadd.log h1ψ.ne'
  have hcomb := (hd1.add hd2).sub hd3
  have halg : ((1 / 2 : ℝ) - p) * ψ⁻¹ + (1 / 2 : ℝ) * (2 + ψ)⁻¹ - (1 + ψ)⁻¹ =
      (1 - p * (1 + ψ) * (2 + ψ)) / (ψ * (1 + ψ) * (2 + ψ)) := by
    have hψ' : ψ ≠ 0 := hψ.ne'
    have h1' : 1 + ψ ≠ 0 := h1ψ.ne'
    have h2' : 2 + ψ ≠ 0 := h2ψ.ne'
    field_simp
    ring
  rw [halg] at hcomb
  exact hcomb.congr_of_eventuallyEq heq

/-- Theorem 4, Step 2: for every `p ∈ [0, 1/2]` and `ψ_V > 0`, `F(ψ) ≤ c_p(ψ_V) * ψ^p` for all
`ψ ∈ [0, ψ_V]`. -/
theorem relF_le_relCp_mul_rpow {p ψV : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hψV : 0 < ψV) :
    ∀ ψ ∈ Set.Icc (0 : ℝ) ψV, relF ψ ≤ relCp p ψV * ψ ^ p := by
  intro ψ ⟨hψ0, hψle⟩
  by_cases hp_eq0 : p = 0
  · subst hp_eq0
    simp only [relCp, ite_true, Real.rpow_zero, mul_one]
    rcases eq_or_lt_of_le hψle with rfl | hlt
    · exact le_rfl
    · exact (relF_strictMono hψ0 hψV.le hlt).le
  · by_cases hp_eq_half : p = 1 / 2
    · subst hp_eq_half
      simp only [relCp, show (1 / 2 : ℝ) ≠ 0 by norm_num, ite_false, ite_true]
      rcases eq_or_lt_of_le hψ0 with rfl | hψ_pos
      · simp [relF]
      · have h := relF_div_sqrt_le hψ_pos
        have hrpow : 0 < ψ ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hψ_pos _
        exact (div_le_iff₀ hrpow).mp h
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_eq0)
      have hp_lt : p < 1 / 2 := lt_of_le_of_ne hp1 hp_eq_half
      rcases eq_or_lt_of_le hψ0 with rfl | hψ_pos
      · have hzero : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp_pos.ne'
        simp [relF, hzero]
      · set ψ0 : ℝ := (-3 + Real.sqrt (1 + 4 / p)) / 2 with hψ0_def
        have hψ0_pos : 0 < ψ0 := by
          have h4p : (8 : ℝ) < 4 / p := by rw [lt_div_iff₀ hp_pos]; linarith
          have h3 : (3 : ℝ) < Real.sqrt (1 + 4 / p) := by
            calc (3 : ℝ) = Real.sqrt 9 := by
                  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              _ < Real.sqrt (1 + 4 / p) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
          linarith
        have hquad : ∀ t > 0, 1 - p * (1 + t) * (2 + t) = p * (ψ0 - t) * (t + ψ0 + 3) := by
          intro t _
          have hsq : (2 * ψ0 + 3) ^ 2 = 1 + 4 / p := by
            have h1 : 2 * ψ0 + 3 = Real.sqrt (1 + 4 / p) := by rw [hψ0_def]; ring
            rw [h1, Real.sq_sqrt (by positivity)]
          have hp_ne : p ≠ 0 := hp_pos.ne'
          have hprod : p * (ψ0 ^ 2 + 3 * ψ0 + 2) = 1 := by
            have h2 : 4 * (ψ0 ^ 2 + 3 * ψ0 + 2) = (2 * ψ0 + 3) ^ 2 - 1 := by ring
            rw [hsq] at h2
            field_simp at h2 ⊢
            linarith
          linarith [show p * (ψ0 - t) * (t + ψ0 + 3) =
            p * (ψ0 ^ 2 + 3 * ψ0 + 2) - p * (1 + t) * (2 + t) by ring]
        let L : ℝ → ℝ := fun t => Real.log (relF t / t ^ p)
        have hL_inc : MonotoneOn L (Set.Ioc 0 ψ0) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 ψ0) ?_ ?_ ?_
          · intro t ht
            exact (hasDerivAt_log_relF_div_rpow ht.1).continuousAt.continuousWithinAt
          · intro t ht
            rw [interior_Ioc] at ht
            exact (hasDerivAt_log_relF_div_rpow ht.1).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [interior_Ioc] at ht
            rw [(hasDerivAt_log_relF_div_rpow ht.1).deriv, hquad t ht.1]
            have hden : 0 < t * (1 + t) * (2 + t) := by
              have := ht.1; positivity
            have hnum : 0 ≤ p * (ψ0 - t) * (t + ψ0 + 3) := by
              have h1 : 0 ≤ ψ0 - t := by linarith [ht.2]
              have h2 : 0 ≤ t + ψ0 + 3 := by linarith [ht.1]
              positivity
            exact div_nonneg hnum hden.le
        have hL_dec : AntitoneOn L (Set.Ici ψ0) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ici ψ0) ?_ ?_ ?_
          · intro t ht
            have ht_pos : 0 < t := lt_of_lt_of_le hψ0_pos ht
            exact (hasDerivAt_log_relF_div_rpow ht_pos).continuousAt.continuousWithinAt
          · intro t ht
            rw [interior_Ici] at ht
            have ht_pos : 0 < t := lt_trans hψ0_pos ht
            exact (hasDerivAt_log_relF_div_rpow ht_pos).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [interior_Ici] at ht
            have ht_pos : 0 < t := lt_trans hψ0_pos ht
            rw [(hasDerivAt_log_relF_div_rpow ht_pos).deriv, hquad t ht_pos]
            have hden : 0 < t * (1 + t) * (2 + t) := by positivity
            have hnum : p * (ψ0 - t) * (t + ψ0 + 3) ≤ 0 := by
              have ht_gt : ψ0 < t := Set.mem_Ioi.mp ht
              have h1 : ψ0 - t ≤ 0 := by linarith
              have h2 : 0 ≤ t + ψ0 + 3 := by linarith
              nlinarith [mul_nonneg hp_pos.le h2]
            exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
        set ψs : ℝ := relPsiStar p ψV with hψs_def
        have hψs_eq : ψs = min ψ0 ψV := rfl
        have hψs_pos : 0 < ψs := relPsiStar_pos hp_pos hp_lt hψV
        have hL_le : L ψ ≤ L ψs := by
          by_cases hcase : ψV ≤ ψ0
          · have hψs' : ψs = ψV := min_eq_right hcase
            rw [hψs']
            exact hL_inc ⟨hψ_pos, le_trans hψle hcase⟩ ⟨hψV, hcase⟩ hψle
          · push Not at hcase
            have hψs' : ψs = ψ0 := min_eq_left hcase.le
            rw [hψs']
            by_cases hψ_le0 : ψ ≤ ψ0
            · exact hL_inc ⟨hψ_pos, hψ_le0⟩ ⟨hψ0_pos, le_rfl⟩ hψ_le0
            · push Not at hψ_le0
              exact hL_dec le_rfl hψ_le0.le hψ_le0.le
        have hrat_le : relF ψ / ψ ^ p ≤ relF ψs / ψs ^ p := by
          have h1 : 0 < relF ψ / ψ ^ p := div_pos (relF_pos hψ_pos) (Real.rpow_pos_of_pos hψ_pos p)
          have h2 : 0 < relF ψs / ψs ^ p := div_pos (relF_pos hψs_pos) (Real.rpow_pos_of_pos hψs_pos p)
          exact (Real.log_le_log_iff h1 h2).mp hL_le
        have hcp_eq : relCp p ψV = relF ψs / ψs ^ p := by
          simp only [relCp, hp_eq0, hp_eq_half, ite_false, hψs_def]
        rw [hcp_eq]
        exact (div_le_iff₀ (Real.rpow_pos_of_pos hψ_pos p)).mp hrat_le

lemma relCp_nonneg {p ψV : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hψV : 0 < ψV) :
    0 ≤ relCp p ψV := by
  have h := relF_le_relCp_mul_rpow hp0 hp1 hψV ψV ⟨hψV.le, le_rfl⟩
  have h1 : 0 ≤ relF ψV := relF_nonneg hψV.le
  have h2 : 0 < ψV ^ p := Real.rpow_pos_of_pos hψV p
  nlinarith

end SpaceChargeLaw
