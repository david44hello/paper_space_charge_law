-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpaceChargeLaw.Proofs.RelativisticMain
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Theorem 2: Arbitrary-3D Coarea Law and Exact 3D Langmuir–Blodgett Ceiling

Proves:
- Theorem 2(a): Curved-3D coarea ceiling (`eq:thm2a`) and strict positivity of the denominator
  even when `M(t) → ∞` at sharp tips/edges on `Γ₀, Γ₁`.
- Theorem 2(b), Step 1: Linearized Langmuir–Blodgett reduction (`eq:lb-lin`) of the radial
  Sturm–Picone operator `S_η[W] = 0` under `η = φ_LB^(3/4)`, `W = φ_LB^(-1/2) y`.
- Theorem 2(b), Step 2a (All concentric spheres, `κ = 2`): exact scaling solution `y₁ = r φ_LB'`,
  strict positivity of `W_sph` by reduction of order.
- Theorem 2(b), Step 2b (All converging coaxial cylinders, `κ = 1`, `r₁ < r₀`): strict
  supersolution `z = φ_LB^(1/2)` with `q(r) = r (φ_LB')² - 4 c_LB φ_LB^(1/2) > 0`, and direct
  Sturm comparison proving `y > 0` on `(r₁, r₀)`.
- Theorem 2(b), Step 2c (Diverging coaxial cylinders, `κ = 1`, `1 < r₁/r₀ ≤ R_conj`): exact
  scaling solution `g(s) = Φ'(s) - (2/3) Φ(s)`, constant Wronskian `W(g, y_sub) = 4/9`, strict
  positivity of `y(s) = y_sub(s₁) g(s) - g(s₁) y_sub(s)` on `(0, s₁)` for `s₁ ∈ (0, s_conj)`,
  conjugate endpoint `s₁ = s_conj`, and sharpness (no positive solution for `s₁ > s_conj`).
- Theorem 2(b), Step 3: Exact 3D kinetic ceiling `I ≤ I_LB` and rigidity via Proposition 1(2).
-/

@[expose] public section

namespace SpaceChargeLaw

open MeasureTheory Filter Topology

/-! ### Theorem 2(a): Curved-3D Coarea Ceiling and Strict Finiteness -/

/-- Theorem 2(a) (`eq:thm2a`): Curved-3D coarea ceiling and strict positivity of the
coarea denominator whenever `M` is bounded on an interior compact subinterval `[t₁, t₂] ⊂ (0, 1)`. -/
theorem thm_2a_curved_coarea (D : DiodeDomain) (P : PhysicalParams)
    (H : VacuumPotential D P.ε₀) (C : CoareaSlicing D H) (F : ColdKineticFlow D P)
    (M : ℝ → ℝ)
    (hM_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < M t)
    (hM_bound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ᵐ x ∂(C.muSlice t), ‖grad3 H.h x‖ ≤ M t)
    (hM_bdd : ∃ t₁ t₂ Mmax : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < 1 ∧ 0 < Mmax ∧
      ∀ t ∈ Set.Icc t₁ t₂, M t ≤ Mmax)
    (hInt_den : IntervalIntegrable (fun t => (t ^ (-(1 : ℝ) / 3) - 1) / M t) volume 0 1) :
    0 < (∫ t in (0 : ℝ)..1, (t ^ (-(1 : ℝ) / 3) - 1) / M t) ∧
    F.I ≤ (2 / 9 : ℝ) * Real.sqrt (2 * P.e / P.m) *
      (H.Cvac * P.V ^ ((3 : ℝ) / 2) / ∫ t in (0 : ℝ)..1, (t ^ (-(1 : ℝ) / 3) - 1) / M t) := by
  -- 1. Prove strict positivity of the coarea denominator using the interior subinterval `[t₁, t₂]`
  have hden_pos : 0 < ∫ t in (0 : ℝ)..1, (t ^ (-(1 : ℝ) / 3) - 1) / M t := by
    rcases hM_bdd with ⟨t₁, t₂, Mmax, ht₁_pos, ht₁₂, ht₂_lt, hMmax_pos, hM_le⟩
    have hnonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ (t ^ (-(1 : ℝ) / 3) - 1) / M t := by
      intro t ht
      have h1 : (1 : ℝ) ≤ t ^ (-(1 : ℝ) / 3) := by
        rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg ht.1.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos ht.1 _)).mpr
          (Real.rpow_le_one ht.1.le ht.2.le (by norm_num))
      exact div_nonneg (by linarith) (hM_pos t ht).le
    have hsplit1 : ∫ t in (0 : ℝ)..1, (t ^ (-(1 : ℝ) / 3) - 1) / M t =
        (∫ t in (0 : ℝ)..t₁, (t ^ (-(1 : ℝ) / 3) - 1) / M t) +
        (∫ t in t₁..t₂, (t ^ (-(1 : ℝ) / 3) - 1) / M t) +
        (∫ t in t₂..1, (t ^ (-(1 : ℝ) / 3) - 1) / M t) := by
      have hi01 : IntervalIntegrable (fun t => (t ^ (-(1 : ℝ) / 3) - 1) / M t) volume 0 t₁ :=
        hInt_den.mono_set (by
          rw [Set.uIcc_of_le ht₁_pos.le, Set.uIcc_of_le zero_le_one]
          exact fun t ht => ⟨ht.1, le_trans ht.2 (lt_trans ht₁₂ ht₂_lt).le⟩)
      have hi12 : IntervalIntegrable (fun t => (t ^ (-(1 : ℝ) / 3) - 1) / M t) volume t₁ t₂ :=
        hInt_den.mono_set (by
          rw [Set.uIcc_of_le ht₁₂.le, Set.uIcc_of_le zero_le_one]
          exact fun t ht => ⟨le_trans ht₁_pos.le ht.1, le_trans ht.2 ht₂_lt.le⟩)
      have hi21 : IntervalIntegrable (fun t => (t ^ (-(1 : ℝ) / 3) - 1) / M t) volume t₂ 1 :=
        hInt_den.mono_set (by
          rw [Set.uIcc_of_le ht₂_lt.le, Set.uIcc_of_le zero_le_one]
          exact fun t ht => ⟨le_trans (lt_trans ht₁_pos ht₁₂).le ht.1, ht.2⟩)
      have hi02 : IntervalIntegrable (fun t => (t ^ (-(1 : ℝ) / 3) - 1) / M t) volume 0 t₂ :=
        hi01.trans hi12
      rw [← intervalIntegral.integral_add_adjacent_intervals hi02 hi21,
        ← intervalIntegral.integral_add_adjacent_intervals hi01 hi12]
    have hnn01 : 0 ≤ ∫ t in (0 : ℝ)..t₁, (t ^ (-(1 : ℝ) / 3) - 1) / M t := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict ht₁_pos.le ?_
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hnonneg t ⟨ht.1, lt_trans ht.2 (lt_trans ht₁₂ ht₂_lt)⟩
    have hnn21 : 0 ≤ ∫ t in t₂..1, (t ^ (-(1 : ℝ) / 3) - 1) / M t := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict ht₂_lt.le ?_
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hnonneg t ⟨lt_trans (lt_trans ht₁_pos ht₁₂) ht.1, ht.2⟩
    have hpos12 : 0 < ∫ t in t₁..t₂, (t ^ (-(1 : ℝ) / 3) - 1) / M t := by
      set c_lb : ℝ := (t₂ ^ (-(1 : ℝ) / 3) - 1) / Mmax
      have hc_lb_pos : 0 < c_lb := by
        have h1 : (1 : ℝ) < t₂ ^ (-(1 : ℝ) / 3) := by
          have ht₂_pos : 0 < t₂ := lt_trans ht₁_pos ht₁₂
          rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg ht₂_pos.le]
          exact (one_lt_inv₀ (Real.rpow_pos_of_pos ht₂_pos _)).mpr
            (Real.rpow_lt_one ht₂_pos.le ht₂_lt (by norm_num))
        exact div_pos (by linarith) hMmax_pos
      have hi12 : IntervalIntegrable (fun t => (t ^ (-(1 : ℝ) / 3) - 1) / M t) volume t₁ t₂ :=
        hInt_den.mono_set (by
          rw [Set.uIcc_of_le ht₁₂.le, Set.uIcc_of_le zero_le_one]
          exact fun t ht => ⟨le_trans ht₁_pos.le ht.1, le_trans ht.2 ht₂_lt.le⟩)
      have hge : ∫ _t in t₁..t₂, c_lb ≤ ∫ t in t₁..t₂, (t ^ (-(1 : ℝ) / 3) - 1) / M t := by
        refine intervalIntegral.integral_mono_on ht₁₂.le intervalIntegrable_const hi12 fun t ht => ?_
        have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ht₁_pos ht.1, lt_of_le_of_lt ht.2 ht₂_lt⟩
        have ht_pos : 0 < t := ht_oo.1
        have ht₂_pos : 0 < t₂ := lt_trans ht₁_pos ht₁₂
        have hpow : t₂ ^ (-(1 : ℝ) / 3) ≤ t ^ (-(1 : ℝ) / 3) := by
          rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg ht₂_pos.le,
            Real.rpow_neg ht_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos _)
            (Real.rpow_le_rpow ht_pos.le ht.2 (by norm_num))
        have hnum_pos : 0 ≤ t₂ ^ (-(1 : ℝ) / 3) - 1 := by
          have h1 : (1 : ℝ) ≤ t₂ ^ (-(1 : ℝ) / 3) := by
            rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg ht₂_pos.le]
            exact (one_le_inv₀ (Real.rpow_pos_of_pos ht₂_pos _)).mpr
              (Real.rpow_le_one ht₂_pos.le ht₂_lt.le (by norm_num))
          linarith
        calc c_lb = (t₂ ^ (-(1 : ℝ) / 3) - 1) / Mmax := rfl
          _ ≤ (t ^ (-(1 : ℝ) / 3) - 1) / Mmax := div_le_div_of_nonneg_right (by linarith) hMmax_pos.le
          _ ≤ (t ^ (-(1 : ℝ) / 3) - 1) / M t :=
              div_le_div_of_nonneg_left (by linarith) (hM_pos t ht_oo) (hM_le t ht)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hge
      have hprod : 0 < (t₂ - t₁) * c_lb := mul_pos (by linarith) hc_lb_pos
      linarith
    linarith
  refine ⟨hden_pos, ?_⟩
  -- 2. Apply Lemma 1(ii) + Proposition 1(1) at `p = 1/2` + curved coarea slicing
  have hpot := lem_1_nonrel_potential_bounds D P H F
  have hJ_bd := lem_1_nonrel_J_bound D P H F
  have hlap_nonneg : ∀ x ∈ D.Ω, 0 ≤ laplacian3 F.φ x := fun x hx => by
    rw [F.gauss_law x hx, F.n_eq x hx]
    exact mul_nonneg (div_nonneg P.he.le P.hε₀.le) ENNReal.toReal_nonneg
  have ⟨hInt1, _, hmaster⟩ := prop_1_master_half D P.hε₀ P.hV H
    F.contOn_φ F.contDiff_φ F.contOn_grad_φ
    (fun x hx => (hpot x hx).1) hlap_nonneg F.φ_Γ₀ (fun x hx => (F.φ_Γ₁ x hx).le) F.φ_ΓN
    F.grad_φ_Γ₀_nonpos F.int_grad_φ_Γ₀ F.int_lap_φ F.int_grad_sq_φ
  have hdef_nonneg : 0 ≤ (8 / 9 : ℝ) * ∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (H.h x) ^ 2 *
      ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / H.h y) x‖ ^ 2 := by
    refine mul_nonneg (by norm_num) (setIntegral_nonneg D.isOpen_Ω.measurableSet fun x hx => ?_)
    have h1 : (1 : ℝ) ≤ (H.h x) ^ (-(1 : ℝ) / 3) := by
      rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg (H.h_pos x hx).le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos (H.h_pos x hx) _)).mpr
        (Real.rpow_le_one (H.h_pos x hx).le (H.h_lt_one x hx).le (by norm_num))
    have : 0 ≤ (H.h x) ^ (-(1 : ℝ) / 3) - 1 := by linarith
    positivity
  have hmaster1 : ∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * Real.sqrt (F.φ x) * laplacian3 F.φ x ≤
      (2 / 9 : ℝ) * P.V ^ ((3 : ℝ) / 2) * (H.Cvac / P.ε₀) := by linarith
  have hconst_pos : 0 < P.ε₀ * Real.sqrt (2 * P.e / P.m) := by
    have := P.hε₀; have := P.he; have := P.hm; positivity
  have hInt_wJ : IntegrableOn (fun x => ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * ‖F.J x‖) D.Ω volume := by
    have hmeas : AEStronglyMeasurable (fun x => ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * ‖F.J x‖)
        (volume.restrict D.Ω) :=
      ((((H.contOn_h.mono subset_closure).rpow_const fun x hx => Or.inl (H.h_pos x hx).ne').sub
        continuousOn_const).mul (F.contOn_J.mono subset_closure).norm).aestronglyMeasurable
        D.isOpen_Ω.measurableSet
    refine (hInt1.const_mul (P.ε₀ * Real.sqrt (2 * P.e / P.m))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet] with x hx
    have hw0 : 0 ≤ (H.h x) ^ (-(1 : ℝ) / 3) - 1 := by
      have h1 : (1 : ℝ) ≤ (H.h x) ^ (-(1 : ℝ) / 3) := by
        rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg (H.h_pos x hx).le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos (H.h_pos x hx) _)).mpr
          (Real.rpow_le_one (H.h_pos x hx).le (H.h_lt_one x hx).le (by norm_num))
      linarith
    rw [Real.norm_of_nonneg (mul_nonneg hw0 (norm_nonneg _))]
    calc ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * ‖F.J x‖
        ≤ ((H.h x) ^ (-(1 : ℝ) / 3) - 1) *
            (P.ε₀ * Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * laplacian3 F.φ x) :=
          mul_le_mul_of_nonneg_left (hJ_bd x hx) hw0
      _ = P.ε₀ * Real.sqrt (2 * P.e / P.m) *
            (((H.h x) ^ (-(1 : ℝ) / 3) - 1) * Real.sqrt (F.φ x) * laplacian3 F.φ x) := by ring
  have hslice := curved_coarea_weight_ge D H C F.contDiff_J F.contOn_J F.div_J F.J_ΓN
    F.int_J_Γ₁ F.I_eq
    (g := fun t => t ^ (-(1 : ℝ) / 3) - 1)
    (fun t ht => by
      have h1 : (1 : ℝ) ≤ t ^ (-(1 : ℝ) / 3) := by
        rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg ht.1.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos ht.1 _)).mpr
          (Real.rpow_le_one ht.1.le ht.2.le (by norm_num))
      linarith)
    hM_pos hM_bound hInt_wJ hInt_den
  have hint_le : ∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * ‖F.J x‖ ≤
      (2 / 9 : ℝ) * Real.sqrt (2 * P.e / P.m) * (H.Cvac * P.V ^ ((3 : ℝ) / 2)) := by
    have h1 : ∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * ‖F.J x‖ ≤
        P.ε₀ * Real.sqrt (2 * P.e / P.m) *
          ∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * Real.sqrt (F.φ x) * laplacian3 F.φ x := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hInt_wJ (hInt1.const_mul _) D.isOpen_Ω.measurableSet fun x hx => ?_
      have hw0 : 0 ≤ (H.h x) ^ (-(1 : ℝ) / 3) - 1 := by
        have h1 : (1 : ℝ) ≤ (H.h x) ^ (-(1 : ℝ) / 3) := by
          rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg (H.h_pos x hx).le]
          exact (one_le_inv₀ (Real.rpow_pos_of_pos (H.h_pos x hx) _)).mpr
            (Real.rpow_le_one (H.h_pos x hx).le (H.h_lt_one x hx).le (by norm_num))
        linarith
      calc ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * ‖F.J x‖
          ≤ ((H.h x) ^ (-(1 : ℝ) / 3) - 1) *
              (P.ε₀ * Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * laplacian3 F.φ x) :=
            mul_le_mul_of_nonneg_left (hJ_bd x hx) hw0
        _ = P.ε₀ * Real.sqrt (2 * P.e / P.m) *
              (((H.h x) ^ (-(1 : ℝ) / 3) - 1) * Real.sqrt (F.φ x) * laplacian3 F.φ x) := by ring
    have h2 := mul_le_mul_of_nonneg_left hmaster1 hconst_pos.le
    have hε₀_ne : P.ε₀ ≠ 0 := P.hε₀.ne'
    have hsimp : P.ε₀ * Real.sqrt (2 * P.e / P.m) *
        ((2 / 9 : ℝ) * P.V ^ ((3 : ℝ) / 2) * (H.Cvac / P.ε₀)) =
        (2 / 9 : ℝ) * Real.sqrt (2 * P.e / P.m) * (H.Cvac * P.V ^ ((3 : ℝ) / 2)) := by
      field_simp
    linarith
  have hdiv := (le_div_iff₀ hden_pos).mpr (le_trans hslice hint_le)
  calc F.I ≤ (2 / 9 : ℝ) * Real.sqrt (2 * P.e / P.m) * (H.Cvac * P.V ^ ((3 : ℝ) / 2)) /
          ∫ t in (0 : ℝ)..1, (t ^ (-(1 : ℝ) / 3) - 1) / M t := hdiv
    _ = (2 / 9 : ℝ) * Real.sqrt (2 * P.e / P.m) *
        (H.Cvac * P.V ^ ((3 : ℝ) / 2) / ∫ t in (0 : ℝ)..1, (t ^ (-(1 : ℝ) / 3) - 1) / M t) := by ring

/-! ### Theorem 2(b): Linearized Langmuir–Blodgett Reduction & All Three Exact Regimes -/

/-- Theorem 2(b), Step 1 (Linearized LB reduction `eq:lb-lin`): substituting `η = φ^(3/4)` and
`W = φ^(-1/2) y` reduces the radial Sturm–Picone operator identically to
`(r^κ y')' + (c_LB / 2) φ^(-3/2) y`. -/
theorem thm_2b_lb_linearization (LB : LangmuirBlodgett1D) (y : ℝ → ℝ)
    (hy : ContDiffOn ℝ 2 y (Set.Ioo (min LB.r₀ LB.r₁) (max LB.r₀ LB.r₁)))
    {r : ℝ} (hr : r ∈ Set.Ioo (min LB.r₀ LB.r₁) (max LB.r₀ LB.r₁)) :
    let η : ℝ → ℝ := fun s => (LB.φLB s) ^ ((3 : ℝ) / 4)
    let W : ℝ → ℝ := fun s => (LB.φLB s) ^ (-(1 : ℝ) / 2) * y s
    r ^ LB.κ * (deriv (fun s => s ^ LB.κ * deriv W s) r / r ^ LB.κ +
        (4 / 3 : ℝ) * (deriv W r * deriv η r / η r) +
        (4 / 3 : ℝ) * W r * (deriv (fun s => s ^ LB.κ * deriv η s) r / (r ^ LB.κ * η r))) =
      (LB.φLB r) ^ (-(1 : ℝ) / 2) *
        (deriv (fun s => s ^ LB.κ * deriv y s) r +
          (LB.cLB / 2) * (LB.φLB r) ^ (-(3 : ℝ) / 2) * y r) := by
  intro η W
  set I := Set.Ioo (min LB.r₀ LB.r₁) (max LB.r₀ LB.r₁)
  have hI_open : IsOpen I := isOpen_Ioo
  have hr_pos : 0 < r := lt_of_lt_of_le (lt_min LB.hr₀ LB.hr₁) hr.1.le
  have hφ_pos : ∀ s ∈ I, 0 < LB.φLB s := LB.φLB_pos
  have hdφ : ∀ s ∈ I, DifferentiableAt ℝ LB.φLB s := fun s hs =>
    (LB.contDiff_φLB.differentiableOn (by decide) s hs).differentiableAt (hI_open.mem_nhds hs)
  have hdy : ∀ s ∈ I, DifferentiableAt ℝ y s := fun s hs =>
    (hy.differentiableOn (by decide) s hs).differentiableAt (hI_open.mem_nhds hs)
  have hd2φ : DifferentiableAt ℝ (deriv LB.φLB) r := by
    have h1 : ContDiffOn ℝ 1 (deriv LB.φLB) I := by
      have h2 := LB.contDiff_φLB.derivWithin (m := 1) hI_open.uniqueDiffOn (by decide)
      exact h2.congr fun s hs => (derivWithin_of_isOpen hI_open hs).symm
    exact (h1.differentiableOn (by decide) r hr).differentiableAt (hI_open.mem_nhds hr)
  have hd2y : DifferentiableAt ℝ (deriv y) r := by
    have h1 : ContDiffOn ℝ 1 (deriv y) I := by
      have h2 := hy.derivWithin (m := 1) hI_open.uniqueDiffOn (by decide)
      exact h2.congr fun s hs => (derivWithin_of_isOpen hI_open hs).symm
    exact (h1.differentiableOn (by decide) r hr).differentiableAt (hI_open.mem_nhds hr)
  -- Express `deriv η s` and `deriv W s` for `s ∈ I`
  have hdη_eq : ∀ s ∈ I, deriv η s = (3 / 4 : ℝ) * (LB.φLB s) ^ (-(1 : ℝ) / 4) * deriv LB.φLB s := by
    intro s hs
    have h1 := ((Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 4) (Or.inl (hφ_pos s hs).ne')).comp s
      (hdφ s hs).hasDerivAt).deriv
    have hexp : (3 : ℝ) / 4 - 1 = -(1 : ℝ) / 4 := by norm_num
    rw [hexp] at h1
    exact h1
  have hdW_eq : ∀ s ∈ I, deriv W s =
      (-(1 / 2 : ℝ)) * (LB.φLB s) ^ (-(3 : ℝ) / 2) * deriv LB.φLB s * y s +
        (LB.φLB s) ^ (-(1 : ℝ) / 2) * deriv y s := by
    intro s hs
    have hp : HasDerivAt (fun t => (LB.φLB t) ^ (-(1 : ℝ) / 2))
        ((-(1 : ℝ) / 2) * (LB.φLB s) ^ (-(3 : ℝ) / 2) * deriv LB.φLB s) s := by
      have h1 := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl (hφ_pos s hs).ne')).comp s
        (hdφ s hs).hasDerivAt
      have hexp : -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 := by norm_num
      rwa [hexp] at h1
    have hmul : HasDerivAt W
        ((-(1 : ℝ) / 2) * (LB.φLB s) ^ (-(3 : ℝ) / 2) * deriv LB.φLB s * y s +
          (LB.φLB s) ^ (-(1 : ℝ) / 2) * deriv y s) s := hp.mul (hdy s hs).hasDerivAt
    rw [hmul.deriv]; ring
  -- Compute `(r^κ η')'` using `(r^κ φ')' = c_LB φ^(-1/2)`
  have hd_rkη : deriv (fun s => s ^ LB.κ * deriv η s) r =
      (3 / 4 : ℝ) * (LB.φLB r) ^ (-(1 : ℝ) / 4) * (LB.cLB * (LB.φLB r) ^ (-(1 : ℝ) / 2)) -
        (3 / 16 : ℝ) * r ^ LB.κ * (LB.φLB r) ^ (-(5 : ℝ) / 4) * (deriv LB.φLB r) ^ 2 := by
    have heq : (fun s => s ^ LB.κ * deriv η s) =ᶠ[𝓝 r]
        fun s => ((3 / 4 : ℝ) * (LB.φLB s) ^ (-(1 : ℝ) / 4)) * (s ^ LB.κ * deriv LB.φLB s) := by
      filter_upwards [hI_open.mem_nhds hr] with s hs
      rw [hdη_eq s hs]; ring
    rw [heq.deriv_eq]
    have h1 : HasDerivAt (fun s => (3 / 4 : ℝ) * (LB.φLB s) ^ (-(1 : ℝ) / 4))
        ((3 / 4 : ℝ) * ((-(1 : ℝ) / 4) * (LB.φLB r) ^ (-(5 : ℝ) / 4) * deriv LB.φLB r)) r := by
      have hrp := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 4) (Or.inl (hφ_pos r hr).ne')).comp r
        (hdφ r hr).hasDerivAt
      have hexp : -(1 : ℝ) / 4 - 1 = -(5 : ℝ) / 4 := by norm_num
      rw [hexp] at hrp
      exact hrp.const_mul (3 / 4 : ℝ)
    have h2 : HasDerivAt (fun s => s ^ LB.κ * deriv LB.φLB s)
        (LB.cLB * (LB.φLB r) ^ (-(1 : ℝ) / 2)) r := by
      have hd_rk : DifferentiableAt ℝ (fun s => s ^ LB.κ * deriv LB.φLB s) r :=
        (differentiableAt_id.pow LB.κ).mul hd2φ
      rw [← LB.ode_φLB r hr]
      exact hd_rk.hasDerivAt
    have h12 : HasDerivAt (fun s => (3 / 4 : ℝ) * (LB.φLB s) ^ (-(1 : ℝ) / 4) * (s ^ LB.κ * deriv LB.φLB s)) _ r :=
      h1.mul h2
    rw [h12.deriv]
    ring
  -- Compute `(r^κ W')'`
  have hd_rkW : deriv (fun s => s ^ LB.κ * deriv W s) r =
      (-(1 / 2 : ℝ)) * (LB.φLB r) ^ (-(3 : ℝ) / 2) * y r * (LB.cLB * (LB.φLB r) ^ (-(1 : ℝ) / 2)) +
      (3 / 4 : ℝ) * r ^ LB.κ * (LB.φLB r) ^ (-(5 : ℝ) / 2) * (deriv LB.φLB r) ^ 2 * y r -
      r ^ LB.κ * (LB.φLB r) ^ (-(3 : ℝ) / 2) * deriv LB.φLB r * deriv y r +
      (LB.φLB r) ^ (-(1 : ℝ) / 2) * deriv (fun s => s ^ LB.κ * deriv y s) r := by
    have heq : (fun s => s ^ LB.κ * deriv W s) =ᶠ[𝓝 r]
        fun s =>
          ((-(1 / 2 : ℝ)) * (LB.φLB s) ^ (-(3 : ℝ) / 2) * y s) * (s ^ LB.κ * deriv LB.φLB s) +
          (LB.φLB s) ^ (-(1 : ℝ) / 2) * (s ^ LB.κ * deriv y s) := by
      filter_upwards [hI_open.mem_nhds hr] with s hs
      rw [hdW_eq s hs]; ring
    rw [heq.deriv_eq]
    have hd_a1 : HasDerivAt (fun s => (-(1 / 2 : ℝ)) * (LB.φLB s) ^ (-(3 : ℝ) / 2) * y s)
        (((-(1 / 2 : ℝ)) * ((-(3 : ℝ) / 2) * (LB.φLB r) ^ (-(5 : ℝ) / 2) * deriv LB.φLB r)) * y r +
          ((-(1 / 2 : ℝ)) * (LB.φLB r) ^ (-(3 : ℝ) / 2)) * deriv y r) r := by
      have hrp := (Real.hasDerivAt_rpow_const (p := -(3 : ℝ) / 2) (Or.inl (hφ_pos r hr).ne')).comp r
        (hdφ r hr).hasDerivAt
      have hexp : -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 := by norm_num
      rw [hexp] at hrp
      exact (hrp.const_mul (-(1 / 2 : ℝ))).mul (hdy r hr).hasDerivAt
    have hd_a2 : HasDerivAt (fun s => s ^ LB.κ * deriv LB.φLB s)
        (LB.cLB * (LB.φLB r) ^ (-(1 : ℝ) / 2)) r := by
      have hd_rk : DifferentiableAt ℝ (fun s => s ^ LB.κ * deriv LB.φLB s) r :=
        (differentiableAt_id.pow LB.κ).mul hd2φ
      rw [← LB.ode_φLB r hr]; exact hd_rk.hasDerivAt
    have hd_b1 : HasDerivAt (fun s => (LB.φLB s) ^ (-(1 : ℝ) / 2))
        ((-(1 : ℝ) / 2) * (LB.φLB r) ^ (-(3 : ℝ) / 2) * deriv LB.φLB r) r := by
      have hrp := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl (hφ_pos r hr).ne')).comp r
        (hdφ r hr).hasDerivAt
      have hexp : -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 := by norm_num
      rwa [hexp] at hrp
    have hd_b2 : HasDerivAt (fun s => s ^ LB.κ * deriv y s)
        (deriv (fun s => s ^ LB.κ * deriv y s) r) r :=
      ((differentiableAt_id.pow LB.κ).mul hd2y).hasDerivAt
    have htot : HasDerivAt (fun s =>
        ((-(1 / 2 : ℝ)) * (LB.φLB s) ^ (-(3 : ℝ) / 2) * y s) * (s ^ LB.κ * deriv LB.φLB s) +
          (LB.φLB s) ^ (-(1 : ℝ) / 2) * (s ^ LB.κ * deriv y s)) _ r :=
      (hd_a1.mul hd_a2).add (hd_b1.mul hd_b2)
    rw [htot.deriv]
    ring
  -- Substitute everything and simplify powers of `φLB r`
  have hφr : 0 < LB.φLB r := hφ_pos r hr
  have hrk_ne : r ^ LB.κ ≠ 0 := pow_ne_zero LB.κ hr_pos.ne'
  have hηr_ne : (LB.φLB r) ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hφr _).ne'
  -- Express all fractional powers of `φLB r` in terms of `t := (LB.φLB r) ^ ((1 : ℝ) / 4)`!
  set t : ℝ := (LB.φLB r) ^ ((1 : ℝ) / 4) with ht_def
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hφr _
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have hp_34 : (LB.φLB r) ^ ((3 : ℝ) / 4) = t ^ 3 := by
    rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul hφr.le]; congr 1; norm_num
  have hp_m14 : (LB.φLB r) ^ (-(1 : ℝ) / 4) = t⁻¹ := by
    rw [ht_def, ← Real.rpow_neg_one, ← Real.rpow_mul hφr.le]; congr 1; norm_num
  have hp_m12 : (LB.φLB r) ^ (-(1 : ℝ) / 2) = t⁻¹ ^ 2 := by
    rw [ht_def, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hφr.le, ← Real.rpow_neg hφr.le]; congr 1; norm_num
  have hp_m54 : (LB.φLB r) ^ (-(5 : ℝ) / 4) = t⁻¹ ^ 5 := by
    rw [ht_def, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hφr.le, ← Real.rpow_neg hφr.le]; congr 1; norm_num
  have hp_m32 : (LB.φLB r) ^ (-(3 : ℝ) / 2) = t⁻¹ ^ 6 := by
    rw [ht_def, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hφr.le, ← Real.rpow_neg hφr.le]; congr 1; norm_num
  have hp_m52 : (LB.φLB r) ^ (-(5 : ℝ) / 2) = t⁻¹ ^ 10 := by
    rw [ht_def, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hφr.le, ← Real.rpow_neg hφr.le]; congr 1; norm_num
  dsimp only [η, W]
  rw [hd_rkW, hdW_eq r hr, hdη_eq r hr, hd_rkη,
    hp_34, hp_m14, hp_m12, hp_m54, hp_m32, hp_m52]
  field_simp
  ring

/-- Theorem 2(b), Step 2a (All concentric spheres, `κ = 2`): `y₁(r) = r φ_LB'(r)` solves the
linearized LB ODE, never vanishes between `r₀` and `r₁`, and reduction of order produces a
strictly positive closed-form weight `W_sph` vanishing at `r₁`. -/
theorem thm_2b_lb_spheres (LB : LangmuirBlodgett1D) (hκ : LB.κ = 2) :
    let I := Set.Ioo (min LB.r₀ LB.r₁) (max LB.r₀ LB.r₁)
    -- (1) `φ_LB'` never vanishes on `I`
    (∀ r ∈ I, deriv LB.φLB r ≠ 0) ∧
    -- (2) `y₁(r) = r φ_LB'(r)` solves `(r² y₁')' + (c_LB/2) φ_LB^(-3/2) y₁ = 0` on `I`
    (∀ r ∈ I,
      deriv (fun s => s ^ 2 * deriv (fun t => t * deriv LB.φLB t) s) r +
        (LB.cLB / 2) * (LB.φLB r) ^ (-(3 : ℝ) / 2) * (r * deriv LB.φLB r) = 0) ∧
    -- (3) The closed-form reduction-of-order weight is strictly positive on `I`
    (∀ r ∈ I,
      0 < (r * |deriv LB.φLB r| / Real.sqrt (LB.φLB r)) *
        |∫ s in r..LB.r₁, (s ^ 4 * (deriv LB.φLB s) ^ 2)⁻¹|) := by
  intro I
  have hI_open : IsOpen I := isOpen_Ioo
  have hderiv_pos_or_neg : ∀ r ∈ I, deriv LB.φLB r ≠ 0 := by
    intro r hr
    -- Since `(s² φ'(s))' = c_LB φ(s)^(-1/2) > 0` on `I` and `r₀² φ'(r₀) = 0`, `r² φ'(r)` is strictly
    -- increasing on `[min r₀ r₁, max r₀ r₁]`, hence strictly `> 0` if `r > r₀` and `< 0` if `r < r₀`!
    let F : ℝ → ℝ := fun s => s ^ 2 * deriv LB.φLB s
    have hF_cont : ContinuousOn F (Set.Icc (min LB.r₀ LB.r₁) (max LB.r₀ LB.r₁)) :=
      (continuousOn_pow 2).mul LB.contOn_deriv_φLB
    have hF_deriv : ∀ s ∈ I, HasDerivAt F (LB.cLB * (LB.φLB s) ^ (-(1 : ℝ) / 2)) s := by
      intro s hs
      have hcd1 : ContDiffOn ℝ 1 (deriv LB.φLB) I :=
        (LB.contDiff_φLB.derivWithin hI_open.uniqueDiffOn (by decide)).congr
          fun t ht => (derivWithin_of_isOpen hI_open ht).symm
      have hd : DifferentiableAt ℝ F s :=
        (differentiableAt_id.pow 2).mul
          ((hcd1.differentiableOn (by decide) s hs).differentiableAt (hI_open.mem_nhds hs))
      have hode := LB.ode_φLB s hs
      rw [hκ] at hode
      rw [← hode]
      exact hd.hasDerivAt
    have hF_strict : StrictMonoOn F (Set.Icc (min LB.r₀ LB.r₁) (max LB.r₀ LB.r₁)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hF_cont ?_
      intro s hs
      rw [interior_Icc] at hs
      rw [(hF_deriv s hs).deriv]
      exact mul_pos LB.hcLB (Real.rpow_pos_of_pos (LB.φLB_pos s hs) _)
    have hF_r0 : F LB.r₀ = 0 := by simp [F, LB.deriv_φLB_r₀]
    have hr_ne0 : r ≠ 0 := (lt_of_lt_of_le (lt_min LB.hr₀ LB.hr₁) hr.1.le).ne'
    rcases lt_or_gt_of_ne LB.hne with hlt | hgt
    · have hr0_lt : LB.r₀ < r := by simpa [min_eq_left hlt.le] using hr.1
      have hFr_pos : 0 < F r := by
        rw [← hF_r0]
        exact hF_strict ⟨min_le_left _ _, le_max_left _ _⟩ ⟨hr.1.le, hr.2.le⟩ hr0_lt
      intro h0; simp [F, h0] at hFr_pos
    · have hr_lt0 : r < LB.r₀ := by simpa [max_eq_left hgt.le] using hr.2
      have hFr_neg : F r < 0 := by
        rw [← hF_r0]
        exact hF_strict ⟨hr.1.le, hr.2.le⟩ ⟨min_le_left _ _, le_max_left _ _⟩ hr_lt0
      intro h0; simp [F, h0] at hFr_neg
  -- Step 2: `y₁(r) = r φ_LB'(r)` solves `(r² y₁')' + (c_LB/2) φ_LB^(-3/2) y₁ = 0`!
  have hy1_ode : ∀ r ∈ I,
      deriv (fun s => s ^ 2 * deriv (fun t => t * deriv LB.φLB t) s) r +
        (LB.cLB / 2) * (LB.φLB r) ^ (-(3 : ℝ) / 2) * (r * deriv LB.φLB r) = 0 := by
    intro r hr
    -- Key algebraic identity: `s² (s φ')' = s * (s² φ')' - s² φ'`!
    have hcd1 : ContDiffOn ℝ 1 (deriv LB.φLB) I :=
      (LB.contDiff_φLB.derivWithin hI_open.uniqueDiffOn (by decide)).congr
        fun t ht => (derivWithin_of_isOpen hI_open ht).symm
    have heq : (fun s => s ^ 2 * deriv (fun t => t * deriv LB.φLB t) s) =ᶠ[𝓝 r]
        fun s => s * (LB.cLB * (LB.φLB s) ^ (-(1 : ℝ) / 2)) - s ^ 2 * deriv LB.φLB s := by
      filter_upwards [hI_open.mem_nhds hr] with s hs
      have hd2 : DifferentiableAt ℝ (deriv LB.φLB) s :=
        (hcd1.differentiableOn (by decide) s hs).differentiableAt (hI_open.mem_nhds hs)
      have hd_prod : HasDerivAt (fun t => t * deriv LB.φLB t)
          (1 * deriv LB.φLB s + s * deriv (deriv LB.φLB) s) s :=
        (hasDerivAt_id s).mul hd2.hasDerivAt
      have hd_rk : HasDerivAt (fun t => t ^ 2 * deriv LB.φLB t)
          ((2 * s) * deriv LB.φLB s + s ^ 2 * deriv (deriv LB.φLB) s) s := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
          simpa using hasDerivAt_pow 2 s
        exact hsq.mul hd2.hasDerivAt
      have hode := LB.ode_φLB s hs
      rw [hκ, hd_rk.deriv] at hode
      rw [hd_prod.deriv, ← hode]
      ring
    rw [heq.deriv_eq]
    have hdφ := (LB.contDiff_φLB.differentiableOn (by decide) r hr).differentiableAt (hI_open.mem_nhds hr)
    have hφ_pos : 0 < LB.φLB r := LB.φLB_pos r hr
    have hd_term1 : HasDerivAt (fun s => s * (LB.cLB * (LB.φLB s) ^ (-(1 : ℝ) / 2)))
        (1 * (LB.cLB * (LB.φLB r) ^ (-(1 : ℝ) / 2)) +
          r * (LB.cLB * ((-(1 : ℝ) / 2) * (LB.φLB r) ^ (-(3 : ℝ) / 2) * deriv LB.φLB r))) r := by
      have hrp := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl hφ_pos.ne')).comp r
        hdφ.hasDerivAt
      have hexp : -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 := by norm_num
      rw [hexp] at hrp
      exact (hasDerivAt_id r).mul (hrp.const_mul LB.cLB)
    have hd_term2 : HasDerivAt (fun s => s ^ 2 * deriv LB.φLB s)
        (LB.cLB * (LB.φLB r) ^ (-(1 : ℝ) / 2)) r := by
      have hd2 : DifferentiableAt ℝ (deriv LB.φLB) r :=
        (hcd1.differentiableOn (by decide) r hr).differentiableAt (hI_open.mem_nhds hr)
      have hode := LB.ode_φLB r hr
      rw [hκ] at hode
      rw [← hode]
      exact ((differentiableAt_id.pow 2).mul hd2).hasDerivAt
    have hsub : HasDerivAt (fun s => s * (LB.cLB * (LB.φLB s) ^ (-(1 : ℝ) / 2)) - s ^ 2 * deriv LB.φLB s) _ r :=
      hd_term1.sub hd_term2
    rw [hsub.deriv]
    ring
  refine ⟨hderiv_pos_or_neg, hy1_ode, ?_⟩
  -- Step 3: Strict positivity of the closed-form integral weight on `I`
  intro r hr
  have hr_pos : 0 < r := lt_of_lt_of_le (lt_min LB.hr₀ LB.hr₁) hr.1.le
  have hpre_pos : 0 < r * |deriv LB.φLB r| / Real.sqrt (LB.φLB r) := by
    have h1 : 0 < |deriv LB.φLB r| := abs_pos.mpr (hderiv_pos_or_neg r hr)
    have h2 : 0 < Real.sqrt (LB.φLB r) := Real.sqrt_pos.mpr (LB.φLB_pos r hr)
    positivity
  refine mul_pos hpre_pos (abs_pos.mpr ?_)
  -- Show `∫ s in r..r₁, (s^4 * φ'(s)^2)⁻¹ ≠ 0`: integrand is continuous & strictly positive on `[r, r₁]` (or `[r₁, r]`)!
  have hderiv_r1_ne : deriv LB.φLB LB.r₁ ≠ 0 := by
    let F : ℝ → ℝ := fun s => s ^ 2 * deriv LB.φLB s
    have hF_cont : ContinuousOn F (Set.Icc (min LB.r₀ LB.r₁) (max LB.r₀ LB.r₁)) :=
      (continuousOn_pow 2).mul LB.contOn_deriv_φLB
    have hF_strict : StrictMonoOn F (Set.Icc (min LB.r₀ LB.r₁) (max LB.r₀ LB.r₁)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hF_cont fun s hs => ?_
      rw [interior_Icc] at hs
      have hcd1 : ContDiffOn ℝ 1 (deriv LB.φLB) I :=
        (LB.contDiff_φLB.derivWithin hI_open.uniqueDiffOn (by decide)).congr
          fun t ht => (derivWithin_of_isOpen hI_open ht).symm
      have hode := LB.ode_φLB s hs
      rw [hκ] at hode
      rw [show deriv F s = LB.cLB * (LB.φLB s) ^ (-(1 : ℝ) / 2) from hode]
      exact mul_pos LB.hcLB (Real.rpow_pos_of_pos (LB.φLB_pos s hs) _)
    have hF_r0 : F LB.r₀ = 0 := by simp [F, LB.deriv_φLB_r₀]
    rcases lt_or_gt_of_ne LB.hne with hlt | hgt
    · have hpos : 0 < F LB.r₁ := by
        rw [← hF_r0]; exact hF_strict ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩ hlt
      intro h0; simp [F, h0] at hpos
    · have hneg : F LB.r₁ < 0 := by
        rw [← hF_r0]; exact hF_strict ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩ hgt
      intro h0; simp [F, h0] at hneg
  have hcont_inv : ContinuousOn (fun s => (s ^ 4 * (deriv LB.φLB s) ^ 2)⁻¹) (Set.uIcc r LB.r₁) := by
    refine ContinuousOn.inv₀ ((continuousOn_pow 4).mul
      ((LB.contOn_deriv_φLB.mono ?_).pow 2)) ?_
    · exact Set.uIcc_subset_Icc ⟨hr.1.le, hr.2.le⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    · intro s hs
      have hs_Icc : s ∈ Set.Icc (min LB.r₀ LB.r₁) (max LB.r₀ LB.r₁) :=
        Set.uIcc_subset_Icc ⟨hr.1.le, hr.2.le⟩ ⟨min_le_right _ _, le_max_right _ _⟩ hs
      have hs_pos : 0 < s := lt_of_lt_of_le (lt_min LB.hr₀ LB.hr₁) hs_Icc.1
      have hds_ne : deriv LB.φLB s ≠ 0 := by
        by_cases hsr1 : s = LB.r₁
        · subst hsr1; exact hderiv_r1_ne
        · refine hderiv_pos_or_neg s ?_
          rcases lt_or_gt_of_ne LB.hne with hlt | hgt
          · rw [Set.uIcc_of_le (by simpa [max_eq_right hlt.le] using hr.2.le)] at hs
            rw [show I = Set.Ioo LB.r₀ LB.r₁ by dsimp only [I]; rw [min_eq_left hlt.le, max_eq_right hlt.le]]
            exact ⟨lt_of_lt_of_le (by simpa [I, min_eq_left hlt.le] using hr.1) hs.1, lt_of_le_of_ne hs.2 hsr1⟩
          · rw [Set.uIcc_of_ge (by simpa [min_eq_right hgt.le] using hr.1.le)] at hs
            rw [show I = Set.Ioo LB.r₁ LB.r₀ by dsimp only [I]; rw [min_eq_right hgt.le, max_eq_left hgt.le]]
            exact ⟨lt_of_le_of_ne hs.1 (Ne.symm hsr1), lt_of_le_of_lt hs.2 (by simpa [I, max_eq_left hgt.le] using hr.2)⟩
      positivity
  rcases lt_or_gt_of_ne LB.hne with hlt | hgt
  · have hrr1 : r < LB.r₁ := by simpa [max_eq_right hlt.le] using hr.2
    have hpos_int : 0 < ∫ s in r..LB.r₁, (s ^ 4 * (deriv LB.φLB s) ^ 2)⁻¹ := by
      rw [intervalIntegral.integral_of_le hrr1.le]
      have hcont' : ContinuousOn (fun s => (s ^ 4 * (deriv LB.φLB s) ^ 2)⁻¹) (Set.Icc r LB.r₁) := by
        rwa [Set.uIcc_of_le hrr1.le] at hcont_inv
      exact (intervalIntegral.integral_pos hrr1 hcont'
        (fun s hs => inv_nonneg.mpr (by positivity))
        ⟨r, ⟨le_rfl, hrr1.le⟩, inv_pos.mpr (mul_pos (pow_pos hr_pos 4)
          (sq_pos_of_ne_zero (hderiv_pos_or_neg r hr)))⟩).trans_eq
        (intervalIntegral.integral_of_le hrr1.le)
    exact hpos_int.ne'
  · have hr1r : LB.r₁ < r := by simpa [min_eq_right hgt.le] using hr.1
    rw [intervalIntegral.integral_symm]
    have hcont' : ContinuousOn (fun s => (s ^ 4 * (deriv LB.φLB s) ^ 2)⁻¹) (Set.Icc LB.r₁ r) := by
      rwa [Set.uIcc_of_ge hr1r.le] at hcont_inv
    have hpos_int : 0 < ∫ s in LB.r₁..r, (s ^ 4 * (deriv LB.φLB s) ^ 2)⁻¹ :=
      intervalIntegral.integral_pos hr1r hcont'
        (fun s hs => inv_nonneg.mpr (by positivity))
        ⟨r, ⟨hr1r.le, le_rfl⟩, inv_pos.mpr (mul_pos (pow_pos hr_pos 4)
          (sq_pos_of_ne_zero (hderiv_pos_or_neg r hr)))⟩
    linarith

/-- Theorem 2(b), Step 2b (All converging coaxial cylinders, `κ = 1`, `0 < r₁ < r₀`):
`z(r) = √(φ_LB(r))` is a strict supersolution (`q(r) = r (φ_LB')² - 4 c_LB √(φ_LB) > 0`), and by
direct Sturm comparison every solution `y` of `(r y')' + (c_LB/2) φ_LB^(-3/2) y = 0` with
`y(r₁) = 0, y'(r₁) > 0` stays strictly positive on `(r₁, r₀)`. -/
theorem thm_2b_lb_converging_cyl (LB : LangmuirBlodgett1D) (hκ : LB.κ = 1) (hconv : LB.r₁ < LB.r₀) :
    let q : ℝ → ℝ := fun r => r * (deriv LB.φLB r) ^ 2 - 4 * LB.cLB * Real.sqrt (LB.φLB r)
    let z : ℝ → ℝ := fun r => Real.sqrt (LB.φLB r)
    -- (1) `q > 0` on `[r₁, r₀)` and `z` is a strict supersolution on `(r₁, r₀)`
    (∀ r ∈ Set.Ioo LB.r₁ LB.r₀,
      0 < q r ∧
      -(deriv (fun s => s * deriv z s) r) - (LB.cLB / 2) * (LB.φLB r) ^ (-(3 : ℝ) / 2) * z r =
        (1 / 4 : ℝ) * (LB.φLB r) ^ (-(3 : ℝ) / 2) * q r) ∧
    -- (2) Direct Sturm comparison: any `C²` solution `y` of `(r y')' + (c_LB/2) φ_LB^(-3/2) y = 0`
    -- with `y(r₁) = 0` and `y'(r₁) > 0` remains strictly positive on `(r₁, r₀)`.
    (∀ y : ℝ → ℝ,
      ContDiffOn ℝ 2 y (Set.Ioo LB.r₁ LB.r₀) →
      ContinuousOn y (Set.Icc LB.r₁ LB.r₀) →
      ContinuousOn (deriv y) (Set.Ico LB.r₁ LB.r₀) →
      (∀ r ∈ Set.Ioo LB.r₁ LB.r₀,
        deriv (fun s => s * deriv y s) r + (LB.cLB / 2) * (LB.φLB r) ^ (-(3 : ℝ) / 2) * y r = 0) →
      y LB.r₁ = 0 →
      0 < deriv y LB.r₁ →
      ∀ r ∈ Set.Ioo LB.r₁ LB.r₀, 0 < y r) := by
  intro q z
  have hI_eq : Set.Ioo (min LB.r₀ LB.r₁) (max LB.r₀ LB.r₁) = Set.Ioo LB.r₁ LB.r₀ := by
    rw [min_eq_right hconv.le, max_eq_left hconv.le]
  have hIcc_eq : Set.Icc (min LB.r₀ LB.r₁) (max LB.r₀ LB.r₁) = Set.Icc LB.r₁ LB.r₀ := by
    rw [min_eq_right hconv.le, max_eq_left hconv.le]
  have hI_open : IsOpen (Set.Ioo LB.r₁ LB.r₀) := isOpen_Ioo
  have hφ_pos : ∀ r ∈ Set.Ioo LB.r₁ LB.r₀, 0 < LB.φLB r := fun r hr =>
    LB.φLB_pos r (by rwa [hI_eq])
  have hφ_cd : ContDiffOn ℝ 2 LB.φLB (Set.Ioo LB.r₁ LB.r₀) := hI_eq ▸ LB.contDiff_φLB
  have hφ_cont : ContinuousOn LB.φLB (Set.Icc LB.r₁ LB.r₀) := hIcc_eq ▸ LB.contOn_φLB
  have hdφ_cont : ContinuousOn (deriv LB.φLB) (Set.Icc LB.r₁ LB.r₀) := hIcc_eq ▸ LB.contOn_deriv_φLB
  have hode : ∀ r ∈ Set.Ioo LB.r₁ LB.r₀,
      deriv (fun s => s * deriv LB.φLB s) r = LB.cLB * (LB.φLB r) ^ (-(1 : ℝ) / 2) := fun r hr => by
    have h := LB.ode_φLB r (by rwa [hI_eq])
    simpa [hκ] using h
  -- First show `deriv LB.φLB r < 0` on `(r₁, r₀)` (since `(r φ')' > 0` and `r₀ φ'(r₀) = 0`)
  have hdφ_neg : ∀ r ∈ Set.Ioo LB.r₁ LB.r₀, deriv LB.φLB r < 0 := by
    intro r hr
    let F : ℝ → ℝ := fun s => s * deriv LB.φLB s
    have hF_strict : StrictMonoOn F (Set.Icc LB.r₁ LB.r₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_id.mul hdφ_cont) fun s hs => ?_
      rw [interior_Icc] at hs
      rw [show deriv F s = LB.cLB * (LB.φLB s) ^ (-(1 : ℝ) / 2) from hode s hs]
      exact mul_pos LB.hcLB (Real.rpow_pos_of_pos (hφ_pos s hs) _)
    have hFr0 : F LB.r₀ = 0 := by simp [F, LB.deriv_φLB_r₀]
    have hFr_lt : F r < 0 := by
      rw [← hFr0]; exact hF_strict ⟨hr.1.le, hr.2.le⟩ ⟨hconv.le, le_rfl⟩ hr.2
    have hr_pos : 0 < r := lt_trans LB.hr₁ hr.1
    nlinarith
  -- Compute `q'(r) = -(deriv φLB r)^2 < 0` on `(r₁, r₀)` and `q(r₀) = 0`!
  have hq_deriv : ∀ r ∈ Set.Ioo LB.r₁ LB.r₀, HasDerivAt q (-(deriv LB.φLB r) ^ 2) r := by
    intro r hr
    have hcd1 : ContDiffOn ℝ 1 (deriv LB.φLB) (Set.Ioo LB.r₁ LB.r₀) :=
      (hφ_cd.derivWithin hI_open.uniqueDiffOn (by decide)).congr
        fun s hs => (derivWithin_of_isOpen hI_open hs).symm
    have hdφ := (hφ_cd.differentiableOn (by decide) r hr).differentiableAt (hI_open.mem_nhds hr)
    have hd2φ := (hcd1.differentiableOn (by decide) r hr).differentiableAt (hI_open.mem_nhds hr)
    have h1 : HasDerivAt (fun s => (s * deriv LB.φLB s) * deriv LB.φLB s)
        ((LB.cLB * (LB.φLB r) ^ (-(1 : ℝ) / 2)) * deriv LB.φLB r +
          (r * deriv LB.φLB r) * deriv (deriv LB.φLB) r) r := by
      have ha : HasDerivAt (fun s => s * deriv LB.φLB s)
          (LB.cLB * (LB.φLB r) ^ (-(1 : ℝ) / 2)) r := by
        rw [← hode r hr]
        exact (differentiableAt_id.mul hd2φ).hasDerivAt
      exact ha.mul hd2φ.hasDerivAt
    have hode_exp : deriv LB.φLB r + r * deriv (deriv LB.φLB) r =
        LB.cLB * (LB.φLB r) ^ (-(1 : ℝ) / 2) := by
      have ha : HasDerivAt (fun s => s * deriv LB.φLB s)
          (1 * deriv LB.φLB r + r * deriv (deriv LB.φLB) r) r :=
        (hasDerivAt_id r).mul hd2φ.hasDerivAt
      rw [← hode r hr, ha.deriv]; ring
    have h2 : HasDerivAt (fun s => 4 * LB.cLB * Real.sqrt (LB.φLB s))
        (4 * LB.cLB * ((1 / 2 : ℝ) * (LB.φLB r) ^ (-(1 : ℝ) / 2) * deriv LB.φLB r)) r := by
      have hsq : HasDerivAt (fun s => (LB.φLB s) ^ ((1 : ℝ) / 2))
          ((1 / 2 : ℝ) * (LB.φLB r) ^ (-(1 : ℝ) / 2) * deriv LB.φLB r) r := by
        have h := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl (hφ_pos r hr).ne')).comp r
          hdφ.hasDerivAt
        have hexp : (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 := by norm_num
        rwa [hexp] at h
      have hsq' : HasDerivAt (fun s => Real.sqrt (LB.φLB s))
          ((1 / 2 : ℝ) * (LB.φLB r) ^ (-(1 : ℝ) / 2) * deriv LB.φLB r) r := by
        refine hsq.congr_of_eventuallyEq (Eventually.of_forall fun s => Real.sqrt_eq_rpow _)
      exact hsq'.const_mul (4 * LB.cLB)
    have hq_eq : q = fun s => (s * deriv LB.φLB s) * deriv LB.φLB s - 4 * LB.cLB * Real.sqrt (LB.φLB s) := by
      ext s; dsimp only [q]; ring
    rw [hq_eq]
    have hsub := h1.sub h2
    have halg : (LB.cLB * (LB.φLB r) ^ (-(1 : ℝ) / 2)) * deriv LB.φLB r +
        (r * deriv LB.φLB r) * deriv (deriv LB.φLB) r -
        4 * LB.cLB * ((1 / 2 : ℝ) * (LB.φLB r) ^ (-(1 : ℝ) / 2) * deriv LB.φLB r) =
        -(deriv LB.φLB r) ^ 2 := by
      have hmul : r * deriv (deriv LB.φLB) r = LB.cLB * (LB.φLB r) ^ (-(1 : ℝ) / 2) - deriv LB.φLB r := by
        linarith
      calc (LB.cLB * (LB.φLB r) ^ (-(1 : ℝ) / 2)) * deriv LB.φLB r +
            (r * deriv LB.φLB r) * deriv (deriv LB.φLB) r -
            4 * LB.cLB * ((1 / 2 : ℝ) * (LB.φLB r) ^ (-(1 : ℝ) / 2) * deriv LB.φLB r)
          = (LB.cLB * (LB.φLB r) ^ (-(1 : ℝ) / 2)) * deriv LB.φLB r +
            deriv LB.φLB r * (r * deriv (deriv LB.φLB) r) -
            2 * LB.cLB * (LB.φLB r) ^ (-(1 : ℝ) / 2) * deriv LB.φLB r := by ring
        _ = -(deriv LB.φLB r) ^ 2 := by rw [hmul]; ring
    rwa [halg] at hsub
  have hq_pos : ∀ r ∈ Set.Ioo LB.r₁ LB.r₀, 0 < q r := by
    intro r hr
    have hq_cont : ContinuousOn q (Set.Icc LB.r₁ LB.r₀) :=
      (continuousOn_id.mul (hdφ_cont.pow 2)).sub (continuousOn_const.mul hφ_cont.sqrt)
    have hq_anti : StrictAntiOn q (Set.Icc LB.r₁ LB.r₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hq_cont fun s hs => ?_
      rw [interior_Icc] at hs
      rw [(hq_deriv s hs).deriv]
      exact neg_lt_zero.mpr (sq_pos_of_ne_zero (hdφ_neg s hs).ne)
    have hqr0 : q LB.r₀ = 0 := by simp [q, LB.deriv_φLB_r₀, LB.φLB_r₀]
    rw [← hqr0]
    exact hq_anti ⟨hr.1.le, hr.2.le⟩ ⟨hconv.le, le_rfl⟩ hr.2
  -- Verify the supersolution identity for `z = √φ_LB`
  have hz_super : ∀ r ∈ Set.Ioo LB.r₁ LB.r₀,
      -(deriv (fun s => s * deriv z s) r) - (LB.cLB / 2) * (LB.φLB r) ^ (-(3 : ℝ) / 2) * z r =
        (1 / 4 : ℝ) * (LB.φLB r) ^ (-(3 : ℝ) / 2) * q r := by
    intro r hr
    have hcd1 : ContDiffOn ℝ 1 (deriv LB.φLB) (Set.Ioo LB.r₁ LB.r₀) :=
      (hφ_cd.derivWithin hI_open.uniqueDiffOn (by decide)).congr
        fun s hs => (derivWithin_of_isOpen hI_open hs).symm
    have hdz_eq : ∀ s ∈ Set.Ioo LB.r₁ LB.r₀,
        deriv z s = (1 / 2 : ℝ) * (LB.φLB s) ^ (-(1 : ℝ) / 2) * deriv LB.φLB s := by
      intro s hs
      have hdφ := (hφ_cd.differentiableOn (by decide) s hs).differentiableAt (hI_open.mem_nhds hs)
      have h := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl (hφ_pos s hs).ne')).comp s
        hdφ.hasDerivAt
      have hexp : (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 := by norm_num
      rw [hexp] at h
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun t => Real.sqrt_eq_rpow _)).deriv
    have heq : (fun s => s * deriv z s) =ᶠ[𝓝 r]
        fun s => ((1 / 2 : ℝ) * (LB.φLB s) ^ (-(1 : ℝ) / 2)) * (s * deriv LB.φLB s) := by
      filter_upwards [hI_open.mem_nhds hr] with s hs
      rw [hdz_eq s hs]; ring
    rw [heq.deriv_eq]
    have hdφ := (hφ_cd.differentiableOn (by decide) r hr).differentiableAt (hI_open.mem_nhds hr)
    have hd2φ := (hcd1.differentiableOn (by decide) r hr).differentiableAt (hI_open.mem_nhds hr)
    have h1 : HasDerivAt (fun s => (1 / 2 : ℝ) * (LB.φLB s) ^ (-(1 : ℝ) / 2))
        ((1 / 2 : ℝ) * ((-(1 : ℝ) / 2) * (LB.φLB r) ^ (-(3 : ℝ) / 2) * deriv LB.φLB r)) r := by
      have h := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl (hφ_pos r hr).ne')).comp r
        hdφ.hasDerivAt
      have hexp : -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 := by norm_num
      rw [hexp] at h
      exact h.const_mul (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun s => s * deriv LB.φLB s)
        (LB.cLB * (LB.φLB r) ^ (-(1 : ℝ) / 2)) r := by
      rw [← hode r hr]; exact (differentiableAt_id.mul hd2φ).hasDerivAt
    have h12 : HasDerivAt (fun s => ((1 / 2 : ℝ) * (LB.φLB s) ^ (-(1 : ℝ) / 2)) * (s * deriv LB.φLB s)) _ r :=
      h1.mul h2
    rw [h12.deriv]
    have hφr : 0 < LB.φLB r := hφ_pos r hr
    have hp1 : (LB.φLB r) ^ (-(1 : ℝ) / 2) * (LB.φLB r) ^ (-(1 : ℝ) / 2) = (LB.φLB r)⁻¹ := by
      rw [← Real.rpow_add hφr, show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    have hp2 : (LB.φLB r) ^ (-(3 : ℝ) / 2) * Real.sqrt (LB.φLB r) = (LB.φLB r)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hφr, show -(3 : ℝ) / 2 + (1 : ℝ) / 2 = -1 by norm_num,
        Real.rpow_neg_one]
    dsimp only [z, q]
    calc -((1 / 2 : ℝ) * ((-(1 : ℝ) / 2) * (LB.φLB r) ^ (-(3 : ℝ) / 2) * deriv LB.φLB r) *
            (r * deriv LB.φLB r) +
          (1 / 2 : ℝ) * (LB.φLB r) ^ (-(1 : ℝ) / 2) * (LB.cLB * (LB.φLB r) ^ (-(1 : ℝ) / 2))) -
          (LB.cLB / 2) * (LB.φLB r) ^ (-(3 : ℝ) / 2) * Real.sqrt (LB.φLB r)
        = (1 / 4 : ℝ) * (LB.φLB r) ^ (-(3 : ℝ) / 2) * (r * (deriv LB.φLB r) ^ 2) -
          (LB.cLB / 2) * ((LB.φLB r) ^ (-(1 : ℝ) / 2) * (LB.φLB r) ^ (-(1 : ℝ) / 2)) -
          (LB.cLB / 2) * ((LB.φLB r) ^ (-(3 : ℝ) / 2) * Real.sqrt (LB.φLB r)) := by ring
      _ = (1 / 4 : ℝ) * (LB.φLB r) ^ (-(3 : ℝ) / 2) * (r * (deriv LB.φLB r) ^ 2) -
          LB.cLB * (LB.φLB r)⁻¹ := by rw [hp1, hp2]; ring
      _ = (1 / 4 : ℝ) * (LB.φLB r) ^ (-(3 : ℝ) / 2) *
            (r * (deriv LB.φLB r) ^ 2 - 4 * LB.cLB * Real.sqrt (LB.φLB r)) := by
          rw [mul_sub, mul_assoc, ← hp2]; ring
  refine ⟨fun r hr => ⟨hq_pos r hr, hz_super r hr⟩, ?_⟩
  -- Part 2: Direct Sturm comparison via Wronskian `W(r) = r * (y'(r) z(r) - y(r) z'(r))`!
  intro y hy_cd hy_cont hdy_cont hy_ode hy_r1 hdy_r1
  -- Suppose for contradiction there exists `r* ∈ (r₁, r₀)` with `y r* ≤ 0`.
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨r_bad, hr_bad_mem, hy_bad_le⟩
  -- Since `y(r₁) = 0` and `y'(r₁) > 0`, `y > 0` on some `(r₁, r₁ + δ)`.
  have hy_pos_right : ∀ᶠ r in 𝓝[>] LB.r₁, 0 < y r := by
    -- `deriv y LB.r₁ > 0` and `y` is `C¹` on `[r₁, r₀)` → `y` is strictly increasing near `r₁`!
    have hcont_dy : Tendsto (deriv y) (𝓝[Set.Ico LB.r₁ LB.r₀] LB.r₁) (𝓝 (deriv y LB.r₁)) :=
      hdy_cont LB.r₁ ⟨le_rfl, hconv⟩
    have hev : ∀ᶠ r in 𝓝[Set.Ico LB.r₁ LB.r₀] LB.r₁, 0 < deriv y r :=
      hcont_dy.eventually (Ioi_mem_nhds hdy_r1)
    rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ_pos, hδ_sub⟩
    filter_upwards [Ioo_mem_nhdsGT (lt_min (by linarith : LB.r₁ < LB.r₁ + δ) hconv)] with r hr
    have hmono : StrictMonoOn y (Set.Icc LB.r₁ r) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (hy_cont.mono (Set.Icc_subset_Icc_right (le_trans hr.2.le (min_le_right _ _)))) fun s hs => ?_
      rw [interior_Icc] at hs
      apply hδ_sub
      refine ⟨?_, ⟨hs.1.le, lt_of_lt_of_le hs.2 (le_trans hr.2.le (min_le_right _ _))⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [hs.1])]
      linarith [hr.2, hs.2, min_le_left (LB.r₁ + δ) LB.r₀]
    rw [← hy_r1]
    exact hmono ⟨le_rfl, hr.1.le⟩ ⟨hr.1.le, le_rfl⟩ hr.1
  -- Let `S = {r ∈ Set.Ioc LB.r₁ r_bad | y r ≤ 0}`; `S` is closed in `[r₁, r_bad]` and nonempty!
  let S : Set ℝ := {r ∈ Set.Icc LB.r₁ r_bad | LB.r₁ < r ∧ y r ≤ 0}
  have hS_ne : S.Nonempty := ⟨r_bad, ⟨hr_bad_mem.1.le, le_rfl⟩, hr_bad_mem.1, hy_bad_le⟩
  rcases Metric.mem_nhdsWithin_iff.mp hy_pos_right with ⟨ε, hε_pos, hε_sub⟩
  set r2 : ℝ := sInf S with hr2_def
  have hr2_ge : LB.r₁ + min (ε / 2) ((r_bad - LB.r₁) / 2) ≤ r2 := by
    refine le_csInf hS_ne fun s hs => ?_
    by_contra hlt
    push Not at hlt
    have hs_pos : 0 < y s := hε_sub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [hs.2.1])]
      linarith [min_le_left (ε / 2) ((r_bad - LB.r₁) / 2)], hs.2.1⟩
    linarith [hs.2.2]
  have hr1_lt_r2 : LB.r₁ < r2 := by
    have : 0 < min (ε / 2) ((r_bad - LB.r₁) / 2) := lt_min (by linarith) (by linarith [hr_bad_mem.1])
    linarith
  have hr2_le_bad : r2 ≤ r_bad := csInf_le ⟨LB.r₁, fun s hs => hs.1.1⟩ ⟨⟨hr_bad_mem.1.le, le_rfl⟩, hr_bad_mem.1, hy_bad_le⟩
  have hr2_lt_r0 : r2 < LB.r₀ := lt_of_le_of_lt hr2_le_bad hr_bad_mem.2
  have hy_pos_Ioo : ∀ r ∈ Set.Ioo LB.r₁ r2, 0 < y r := by
    intro r hr
    by_contra hle; push Not at hle
    have hmem : r ∈ S := ⟨⟨hr.1.le, le_trans hr.2.le hr2_le_bad⟩, hr.1, hle⟩
    have := csInf_le ⟨LB.r₁, fun (s : ℝ) (hs : s ∈ S) => hs.1.1⟩ hmem
    linarith [hr.2]
  -- By continuity of `y`, `y r2 = 0` and `deriv y r2 ≤ 0`!
  have hy_r2 : y r2 = 0 := by
    have hge0 : 0 ≤ y r2 := by
      have hlim' : Tendsto y (𝓝[Set.Ioo LB.r₁ r2] r2) (𝓝 (y r2)) :=
        (hy_cont r2 ⟨hr1_lt_r2.le, hr2_lt_r0.le⟩).mono_left
          (nhdsWithin_mono r2 fun (s : ℝ) (hs : s ∈ Set.Ioo LB.r₁ r2) => ⟨hs.1.le, le_trans hs.2.le hr2_lt_r0.le⟩)
      have : NeBot (𝓝[Set.Ioo LB.r₁ r2] r2) := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hr1_lt_r2.ne]
        exact ⟨hr1_lt_r2.le, le_rfl⟩
      exact ge_of_tendsto hlim' (eventually_nhdsWithin_of_forall fun s hs => (hy_pos_Ioo s hs).le)
    have hle0 : y r2 ≤ 0 := by
      have hcl : r2 ∈ closure S := csInf_mem_closure hS_ne ⟨LB.r₁, fun (s : ℝ) (hs : s ∈ S) => hs.1.1⟩
      have hlim : Tendsto y (𝓝[S] r2) (𝓝 (y r2)) :=
        (hy_cont r2 ⟨hr1_lt_r2.le, hr2_lt_r0.le⟩).mono_left
          (nhdsWithin_mono r2 fun (s : ℝ) (hs : s ∈ S) => ⟨hs.1.1, le_trans hs.1.2 hr_bad_mem.2.le⟩)
      have : NeBot (𝓝[S] r2) := mem_closure_iff_nhdsWithin_neBot.mp hcl
      exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs => hs.2.2)
    exact le_antisymm hle0 hge0
  have hdy_r2_le : deriv y r2 ≤ 0 := by
    have hd : HasDerivAt y (deriv y r2) r2 :=
      ((hy_cd.differentiableOn (by decide) r2 ⟨hr1_lt_r2, hr2_lt_r0⟩).differentiableAt
        (hI_open.mem_nhds ⟨hr1_lt_r2, hr2_lt_r0⟩)).hasDerivAt
    have hlim : Tendsto (slope y r2) (𝓝[Set.Ioo LB.r₁ r2] r2) (𝓝 (deriv y r2)) :=
      hd.tendsto_slope.mono_left (nhdsWithin_mono r2 fun (s : ℝ) (hs : s ∈ Set.Ioo LB.r₁ r2) => hs.2.ne)
    have : NeBot (𝓝[Set.Ioo LB.r₁ r2] r2) := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hr1_lt_r2.ne]
      exact ⟨hr1_lt_r2.le, le_rfl⟩
    exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs => by
      rw [slope_def_field, hy_r2, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos (hy_pos_Ioo s hs).le (by linarith [hs.2]))
  -- Now evaluate the continuous Wronskian `W_wr_ext(r) = r * (y'(r) z(r) - y(r) * (1/2) φ^(-1/2) φ'(r))` on `[r₁, r2]`!
  -- `W_wr_ext(r₁) = r₁ y'(r₁) √V > 0`, `W_wr_ext(r2) = r2 y'(r2) √(φ(r2)) ≤ 0`,
  -- YET `W_wr_ext'(r) = (1/4) φ^(-3/2) q(r) y(r) > 0` on `(r₁, r2)` — CONTRADICTION!
  let W_wr_ext : ℝ → ℝ := fun r =>
    r * (deriv y r * z r - y r * ((1 / 2 : ℝ) * (LB.φLB r) ^ (-(1 : ℝ) / 2) * deriv LB.φLB r))
  have hz_pos_Icc : ∀ r ∈ Set.Icc LB.r₁ r2, 0 < LB.φLB r := fun r hr => by
    rcases eq_or_lt_of_le hr.1 with rfl | hgt
    · rw [LB.φLB_r₁]; exact LB.hV
    · exact hφ_pos r ⟨hgt, lt_of_le_of_lt hr.2 hr2_lt_r0⟩
  have hW_cont : ContinuousOn W_wr_ext (Set.Icc LB.r₁ r2) := by
    have hsub : Set.Icc LB.r₁ r2 ⊆ Set.Icc LB.r₁ LB.r₀ := Set.Icc_subset_Icc_right hr2_lt_r0.le
    have hsub_co : Set.Icc LB.r₁ r2 ⊆ Set.Ico LB.r₁ LB.r₀ := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hr2_lt_r0⟩
    have hdz_c : ContinuousOn (fun s => (1 / 2 : ℝ) * (LB.φLB s) ^ (-(1 : ℝ) / 2) * deriv LB.φLB s)
        (Set.Icc LB.r₁ r2) :=
      (continuousOn_const.mul ((hφ_cont.mono hsub).rpow_const
        (fun s hs => Or.inl (hz_pos_Icc s hs).ne'))).mul (hdφ_cont.mono hsub)
    exact continuousOn_id.mul
      (((hdy_cont.mono hsub_co).mul (hφ_cont.mono hsub).sqrt).sub ((hy_cont.mono hsub).mul hdz_c))
  have hW_deriv_pos : ∀ r ∈ Set.Ioo LB.r₁ r2, 0 < deriv W_wr_ext r := by
    intro r hr
    have hr_I : r ∈ Set.Ioo LB.r₁ LB.r₀ := ⟨hr.1, lt_trans hr.2 hr2_lt_r0⟩
    have hdz_eq : ∀ s ∈ Set.Ioo LB.r₁ LB.r₀,
        deriv z s = (1 / 2 : ℝ) * (LB.φLB s) ^ (-(1 : ℝ) / 2) * deriv LB.φLB s := by
      intro s hs
      have hdφ := (hφ_cd.differentiableOn (by decide) s hs).differentiableAt (hI_open.mem_nhds hs)
      have h := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl (hφ_pos s hs).ne')).comp s
        hdφ.hasDerivAt
      have hexp : (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 := by norm_num
      rw [hexp] at h
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun t => Real.sqrt_eq_rpow _)).deriv
    have heq : W_wr_ext =ᶠ[𝓝 r] fun s => (s * deriv y s) * z s - y s * (s * deriv z s) := by
      filter_upwards [hI_open.mem_nhds hr_I] with s hs
      dsimp only [W_wr_ext]
      rw [hdz_eq s hs]; ring
    rw [heq.deriv_eq]
    have hcd1_y : ContDiffOn ℝ 1 (deriv y) (Set.Ioo LB.r₁ LB.r₀) :=
      (hy_cd.derivWithin hI_open.uniqueDiffOn (by decide)).congr
        fun s hs => (derivWithin_of_isOpen hI_open hs).symm
    have hcd1_φ : ContDiffOn ℝ 1 (deriv LB.φLB) (Set.Ioo LB.r₁ LB.r₀) :=
      (hφ_cd.derivWithin hI_open.uniqueDiffOn (by decide)).congr
        fun s hs => (derivWithin_of_isOpen hI_open hs).symm
    have hdy_at := (hy_cd.differentiableOn (by decide) r hr_I).differentiableAt (hI_open.mem_nhds hr_I)
    have hd2y_at := (hcd1_y.differentiableOn (by decide) r hr_I).differentiableAt (hI_open.mem_nhds hr_I)
    have hdφ_at := (hφ_cd.differentiableOn (by decide) r hr_I).differentiableAt (hI_open.mem_nhds hr_I)
    have hd2φ_at := (hcd1_φ.differentiableOn (by decide) r hr_I).differentiableAt (hI_open.mem_nhds hr_I)
    have hdz_at : HasDerivAt z (deriv z r) r := by
      have h := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl (hφ_pos r hr_I).ne')).comp r
        hdφ_at.hasDerivAt
      have hexp : (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 := by norm_num
      rw [hexp] at h
      have h' := h.congr_of_eventuallyEq (Eventually.of_forall fun t => Real.sqrt_eq_rpow _)
      rwa [hdz_eq r hr_I]
    have hd_ry : HasDerivAt (fun s => s * deriv y s) (deriv (fun s => s * deriv y s) r) r :=
      (differentiableAt_id.mul hd2y_at).hasDerivAt
    have hd_rz : HasDerivAt (fun s => s * deriv z s) (deriv (fun s => s * deriv z s) r) r := by
      have heq_rz : (fun s => s * deriv z s) =ᶠ[𝓝 r]
          fun s => ((1 / 2 : ℝ) * (LB.φLB s) ^ (-(1 : ℝ) / 2)) * (s * deriv LB.φLB s) := by
        filter_upwards [hI_open.mem_nhds hr_I] with s hs
        rw [hdz_eq s hs]; ring
      have hd_rhs : DifferentiableAt ℝ
          (fun s => ((1 / 2 : ℝ) * (LB.φLB s) ^ (-(1 : ℝ) / 2)) * (s * deriv LB.φLB s)) r := by
        have h1 : DifferentiableAt ℝ (fun s => (LB.φLB s) ^ (-(1 : ℝ) / 2)) r :=
          ((Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl (hφ_pos r hr_I).ne')).comp r
            hdφ_at.hasDerivAt).differentiableAt
        exact (h1.const_mul (1 / 2 : ℝ)).mul (differentiableAt_id.mul hd2φ_at)
      exact (hd_rhs.congr_of_eventuallyEq heq_rz).hasDerivAt
    have hsubW : HasDerivAt (fun s => (s * deriv y s) * z s - y s * (s * deriv z s)) _ r :=
      (hd_ry.mul hdz_at).sub (hdy_at.hasDerivAt.mul hd_rz)
    rw [hsubW.deriv]
    have hyode := hy_ode r hr_I
    have hzsup := hz_super r hr_I
    have hval : deriv (fun s => s * deriv y s) r * z r + r * deriv y r * deriv z r -
        (deriv y r * (r * deriv z r) + y r * deriv (fun s => s * deriv z s) r) =
        y r * ((1 / 4 : ℝ) * (LB.φLB r) ^ (-(3 : ℝ) / 2) * q r) := by
      have h1 : deriv (fun s => s * deriv y s) r =
          -((LB.cLB / 2) * (LB.φLB r) ^ (-(3 : ℝ) / 2) * y r) := by linarith
      have h2 : -(deriv (fun s => s * deriv z s) r) =
          (LB.cLB / 2) * (LB.φLB r) ^ (-(3 : ℝ) / 2) * z r +
            (1 / 4 : ℝ) * (LB.φLB r) ^ (-(3 : ℝ) / 2) * q r := by linarith
      calc deriv (fun s => s * deriv y s) r * z r + r * deriv y r * deriv z r -
            (deriv y r * (r * deriv z r) + y r * deriv (fun s => s * deriv z s) r)
          = deriv (fun s => s * deriv y s) r * z r + y r * (-(deriv (fun s => s * deriv z s) r)) := by ring
        _ = y r * ((1 / 4 : ℝ) * (LB.φLB r) ^ (-(3 : ℝ) / 2) * q r) := by rw [h1, h2]; ring
    rw [hval]
    have hy_pos := hy_pos_Ioo r hr
    have hq_p := hq_pos r hr_I
    have hφ_p := hφ_pos r hr_I
    positivity
  have hW_mono : StrictMonoOn W_wr_ext (Set.Icc LB.r₁ r2) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hW_cont fun r hr => ?_
    rw [interior_Icc] at hr
    exact hW_deriv_pos r hr
  have hW_lt : W_wr_ext LB.r₁ < W_wr_ext r2 :=
    hW_mono ⟨le_rfl, hr1_lt_r2.le⟩ ⟨hr1_lt_r2.le, le_rfl⟩ hr1_lt_r2
  have hW_r1_pos : 0 < W_wr_ext LB.r₁ := by
    dsimp only [W_wr_ext, z]
    rw [hy_r1, zero_mul, sub_zero, LB.φLB_r₁]
    have h1 := LB.hr₁
    have h2 := Real.sqrt_pos.mpr LB.hV
    positivity
  have hW_r2_le : W_wr_ext r2 ≤ 0 := by
    dsimp only [W_wr_ext, z]
    rw [hy_r2, zero_mul, sub_zero]
    have hr2_pos : 0 < r2 := lt_trans LB.hr₁ hr1_lt_r2
    have hsq_nn : 0 ≤ Real.sqrt (LB.φLB r2) := Real.sqrt_nonneg _
    exact mul_nonpos_of_nonneg_of_nonpos hr2_pos.le
      (mul_nonpos_of_nonpos_of_nonneg hdy_r2_le hsq_nn)
  linarith

/-- Theorem 2(b), Step 2c (Diverging coaxial cylinders, `κ = 1`, logarithmic coordinate
`s = ln(r/r₀) > 0`, dimensionless LB ODE `Φ'' = (4/9) e^s Φ^(-1/2)`):
1. Exact scaling solution `g(s) = Φ'(s) - (2/3) Φ(s)` solves `y'' + (2/9) e^s Φ^(-3/2) y = 0`.
2. Constant Wronskian `W(g, y_sub) = 4/9` for any solution `y_sub` of the linearized ODE.
3. For every `s₁ ∈ (0, s_conj)` where `y_sub > 0` on `(0, s_conj)` and `y_sub(s_conj) = 0`,
   `y(s) = y_sub(s₁) g(s) - g(s₁) y_sub(s)` solves the ODE with `y(s₁) = 0`, `-y'(s₁) = 4/9 > 0`,
   equals `(4/9) y_sub(s) y_sub(s₁) ∫_s^{s₁} y_sub(σ)^(-2) dσ`, and is strictly positive on `(0, s₁)`.
4. Sharpness of `s_conj`: for any `s₁ > s_conj`, no linear combination `y = c₁ g + c₂ y_sub`
   with `y(s₁) = 0` can stay strictly positive on `(0, s₁)`. -/
theorem thm_2b_lb_diverging_cyl (Φ y_sub : ℝ → ℝ) (s_conj : ℝ)
    (hs_conj : 0 < s_conj)
    (hΦ_cd : ContDiffOn ℝ 2 Φ (Set.Ioi (0 : ℝ)))
    (hΦ_pos : ∀ s > 0, 0 < Φ s)
    (hΦ_ode : ∀ s > 0, deriv (deriv Φ) s = (4 / 9 : ℝ) * Real.exp s * (Φ s) ^ (-(1 : ℝ) / 2))
    (hy_sub_cd : ContDiffOn ℝ 2 y_sub (Set.Ioi (0 : ℝ)))
    (hy_sub_ode : ∀ s > 0,
      deriv (deriv y_sub) s + (2 / 9 : ℝ) * Real.exp s * (Φ s) ^ (-(3 : ℝ) / 2) * y_sub s = 0)
    (hW_val : ∃ s₀ > 0,
      (deriv Φ s₀ - (2 / 3 : ℝ) * Φ s₀) * deriv y_sub s₀ -
        deriv (fun t => deriv Φ t - (2 / 3 : ℝ) * Φ t) s₀ * y_sub s₀ = 4 / 9)
    (hy_sub_pos : ∀ s ∈ Set.Ioo (0 : ℝ) s_conj, 0 < y_sub s)
    (hy_sub_zero : y_sub s_conj = 0)
    (hdom : Tendsto (fun s => (deriv Φ s - (2 / 3 : ℝ) * Φ s) / y_sub s) (𝓝[>] 0) atTop) :
    let g : ℝ → ℝ := fun s => deriv Φ s - (2 / 3 : ℝ) * Φ s
    -- (1) `g` solves the linearized ODE on `(0, ∞)`
    (∀ s > 0, deriv (deriv g) s + (2 / 9 : ℝ) * Real.exp s * (Φ s) ^ (-(3 : ℝ) / 2) * g s = 0) ∧
    -- (2) Constant Wronskian `W(g, y_sub) ≡ 4/9` on `(0, ∞)`
    (∀ s > 0, g s * deriv y_sub s - deriv g s * y_sub s = 4 / 9) ∧
    -- (3) Exact positive solution on `(0, s₁)` for every `s₁ ∈ (0, s_conj)`
    (∀ s₁ ∈ Set.Ioo (0 : ℝ) s_conj,
      let y : ℝ → ℝ := fun s => y_sub s₁ * g s - g s₁ * y_sub s
      y s₁ = 0 ∧
      -deriv y s₁ = 4 / 9 ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) s₁,
        y s = (4 / 9 : ℝ) * y_sub s * y_sub s₁ * ∫ σ in s..s₁, ((y_sub σ) ^ 2)⁻¹ ∧
        0 < y s)) ∧
    -- (4) Sharpness: for `s₁ > s_conj`, no combination `c₁ g + c₂ y_sub` vanishes at `s₁` and stays `> 0` on `(0, s₁)`
    (∀ s₁ > s_conj, ∀ c₁ c₂ : ℝ,
      c₁ * g s₁ + c₂ * y_sub s₁ = 0 →
      ¬ (∀ s ∈ Set.Ioo (0 : ℝ) s₁, 0 < c₁ * g s + c₂ * y_sub s)) := by
  intro g
  have hIoi : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
  have hdΦ : ∀ s > 0, DifferentiableAt ℝ Φ s := fun s hs =>
    (hΦ_cd.differentiableOn (by decide) s hs).differentiableAt (hIoi.mem_nhds hs)
  have hd2Φ : ∀ s > 0, DifferentiableAt ℝ (deriv Φ) s := by
    have hcd1 : ContDiffOn ℝ 1 (deriv Φ) (Set.Ioi (0 : ℝ)) :=
      (hΦ_cd.derivWithin hIoi.uniqueDiffOn (by decide)).congr
        fun s hs => (derivWithin_of_isOpen hIoi hs).symm
    exact fun s hs => (hcd1.differentiableOn (by decide) s hs).differentiableAt (hIoi.mem_nhds hs)
  have hdg_eq : ∀ s > 0, deriv g s =
      (4 / 9 : ℝ) * Real.exp s * (Φ s) ^ (-(1 : ℝ) / 2) - (2 / 3 : ℝ) * deriv Φ s := by
    intro s hs
    have h1 : HasDerivAt g (deriv (deriv Φ) s - (2 / 3 : ℝ) * deriv Φ s) s :=
      (hd2Φ s hs).hasDerivAt.sub ((hdΦ s hs).hasDerivAt.const_mul (2 / 3 : ℝ))
    rw [h1.deriv, hΦ_ode s hs]
  have hg_ode : ∀ s > 0,
      deriv (deriv g) s + (2 / 9 : ℝ) * Real.exp s * (Φ s) ^ (-(3 : ℝ) / 2) * g s = 0 := by
    intro s hs
    have heq : deriv g =ᶠ[𝓝 s] fun t =>
        (4 / 9 : ℝ) * Real.exp t * (Φ t) ^ (-(1 : ℝ) / 2) - (2 / 3 : ℝ) * deriv Φ t := by
      filter_upwards [hIoi.mem_nhds hs] with t ht
      exact hdg_eq t ht
    rw [heq.deriv_eq]
    have hφp : 0 < Φ s := hΦ_pos s hs
    have h1 : HasDerivAt (fun t => (4 / 9 : ℝ) * Real.exp t) ((4 / 9 : ℝ) * Real.exp s) s :=
      (Real.hasDerivAt_exp s).const_mul (4 / 9 : ℝ)
    have h2 : HasDerivAt (fun t => (Φ t) ^ (-(1 : ℝ) / 2))
        ((-(1 : ℝ) / 2) * (Φ s) ^ (-(3 : ℝ) / 2) * deriv Φ s) s := by
      have hrp := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl hφp.ne')).comp s
        (hdΦ s hs).hasDerivAt
      have hexp : -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 := by norm_num
      rwa [hexp] at hrp
    have h3 : HasDerivAt (fun t => (2 / 3 : ℝ) * deriv Φ t)
        ((2 / 3 : ℝ) * ((4 / 9 : ℝ) * Real.exp s * (Φ s) ^ (-(1 : ℝ) / 2))) s := by
      rw [← hΦ_ode s hs]
      exact (hd2Φ s hs).hasDerivAt.const_mul (2 / 3 : ℝ)
    have hsubg : HasDerivAt (fun t => (4 / 9 : ℝ) * Real.exp t * (Φ t) ^ (-(1 : ℝ) / 2) - (2 / 3 : ℝ) * deriv Φ t) _ s :=
      (h1.mul h2).sub h3
    rw [hsubg.deriv]
    have hpow : (Φ s) ^ (-(3 : ℝ) / 2) * Φ s = (Φ s) ^ (-(1 : ℝ) / 2) := by
      conv_rhs => rw [show -(1 : ℝ) / 2 = -(3 : ℝ) / 2 + 1 by norm_num]
      rw [Real.rpow_add hφp, Real.rpow_one]
    dsimp only [g]
    calc (4 / 9 : ℝ) * Real.exp s * (Φ s) ^ (-(1 : ℝ) / 2) +
          (4 / 9 : ℝ) * Real.exp s * (-(1 : ℝ) / 2 * (Φ s) ^ (-(3 : ℝ) / 2) * deriv Φ s) -
          (2 / 3 : ℝ) * ((4 / 9 : ℝ) * Real.exp s * (Φ s) ^ (-(1 : ℝ) / 2)) +
          (2 / 9 : ℝ) * Real.exp s * (Φ s) ^ (-(3 : ℝ) / 2) * (deriv Φ s - (2 / 3 : ℝ) * Φ s)
        = (4 / 27 : ℝ) * Real.exp s * (Φ s) ^ (-(1 : ℝ) / 2) -
          (4 / 27 : ℝ) * Real.exp s * ((Φ s) ^ (-(3 : ℝ) / 2) * Φ s) := by ring
      _ = 0 := by rw [hpow]; ring
  -- Constant Wronskian on `(0, ∞)`
  have hdy_sub : ∀ s > 0, DifferentiableAt ℝ y_sub s := fun s hs =>
    (hy_sub_cd.differentiableOn (by decide) s hs).differentiableAt (hIoi.mem_nhds hs)
  have hd2y_sub : ∀ s > 0, DifferentiableAt ℝ (deriv y_sub) s := by
    have hcd1 : ContDiffOn ℝ 1 (deriv y_sub) (Set.Ioi (0 : ℝ)) :=
      (hy_sub_cd.derivWithin hIoi.uniqueDiffOn (by decide)).congr
        fun s hs => (derivWithin_of_isOpen hIoi hs).symm
    exact fun s hs => (hcd1.differentiableOn (by decide) s hs).differentiableAt (hIoi.mem_nhds hs)
  have hdg_at : ∀ s > 0, DifferentiableAt ℝ g s := fun s hs =>
    (hd2Φ s hs).sub ((hdΦ s hs).const_mul (2 / 3 : ℝ))
  have hd2g_at : ∀ s > 0, DifferentiableAt ℝ (deriv g) s := by
    intro s hs
    have heq : deriv g =ᶠ[𝓝 s] fun t =>
        (4 / 9 : ℝ) * Real.exp t * (Φ t) ^ (-(1 : ℝ) / 2) - (2 / 3 : ℝ) * deriv Φ t := by
      filter_upwards [hIoi.mem_nhds hs] with t ht
      exact hdg_eq t ht
    have h1 : DifferentiableAt ℝ (fun t => (Φ t) ^ (-(1 : ℝ) / 2)) s :=
      ((Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl (hΦ_pos s hs).ne')).comp s
        (hdΦ s hs).hasDerivAt).differentiableAt
    have hd_rhs : DifferentiableAt ℝ
        (fun t => (4 / 9 : ℝ) * Real.exp t * (Φ t) ^ (-(1 : ℝ) / 2) - (2 / 3 : ℝ) * deriv Φ t) s :=
      (((Real.hasDerivAt_exp s).differentiableAt.const_mul (4 / 9 : ℝ)).mul h1).sub
        ((hd2Φ s hs).const_mul (2 / 3 : ℝ))
    exact hd_rhs.congr_of_eventuallyEq heq
  let W : ℝ → ℝ := fun s => g s * deriv y_sub s - deriv g s * y_sub s
  have hW_deriv0 : ∀ s > 0, deriv W s = 0 := by
    intro s hs
    have hd : HasDerivAt W
        ((deriv g s * deriv y_sub s + g s * deriv (deriv y_sub) s) -
          (deriv (deriv g) s * y_sub s + deriv g s * deriv y_sub s)) s :=
      ((hdg_at s hs).hasDerivAt.mul (hd2y_sub s hs).hasDerivAt).sub
        ((hd2g_at s hs).hasDerivAt.mul (hdy_sub s hs).hasDerivAt)
    rw [hd.deriv]
    have h1 := hy_sub_ode s hs
    have h2 := hg_ode s hs
    have heq1 : deriv (deriv y_sub) s = -((2 / 9 : ℝ) * Real.exp s * (Φ s) ^ (-(3 : ℝ) / 2) * y_sub s) := by
      linarith
    have heq2 : deriv (deriv g) s = -((2 / 9 : ℝ) * Real.exp s * (Φ s) ^ (-(3 : ℝ) / 2) * g s) := by
      linarith
    rw [heq1, heq2]; ring
  have hW_const : ∀ s > 0, W s = 4 / 9 := by
    rcases hW_val with ⟨s₀, hs₀, hWs₀⟩
    have hdiff_W : DifferentiableOn ℝ W (Set.Ioi (0 : ℝ)) := fun t ht =>
      (((hdg_at t ht).mul (hd2y_sub t ht)).sub ((hd2g_at t ht).mul (hdy_sub t ht))).differentiableWithinAt
    have hmono : MonotoneOn W (Set.Ioi (0 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Ioi 0) hdiff_W.continuousOn
        (hdiff_W.mono interior_subset) fun t ht => by rw [interior_Ioi] at ht; rw [hW_deriv0 t ht]
    have hanti : AntitoneOn W (Set.Ioi (0 : ℝ)) :=
      antitoneOn_of_deriv_nonpos (convex_Ioi 0) hdiff_W.continuousOn
        (hdiff_W.mono interior_subset) fun t ht => by rw [interior_Ioi] at ht; rw [hW_deriv0 t ht]
    intro s hs
    rcases le_total s s₀ with hle | hge
    · exact (le_antisymm (hmono hs hs₀ hle) (hanti hs hs₀ hle)).trans hWs₀
    · exact (le_antisymm (hanti hs₀ hs hge) (hmono hs₀ hs hge)).trans hWs₀
  refine ⟨hg_ode, hW_const, ?_, ?_⟩
  · -- Part (3): Explicit integral formula and positivity on `(0, s₁)` for `s₁ ∈ (0, s_conj)`
    intro s₁ hs₁
    let y : ℝ → ℝ := fun s => y_sub s₁ * g s - g s₁ * y_sub s
    refine ⟨by simp; ring, ?_, ?_⟩
    · have hdy : HasDerivAt y (y_sub s₁ * deriv g s₁ - g s₁ * deriv y_sub s₁) s₁ :=
        ((hdg_at s₁ hs₁.1).hasDerivAt.const_mul (y_sub s₁)).sub
          ((hdy_sub s₁ hs₁.1).hasDerivAt.const_mul (g s₁))
      rw [hdy.deriv]
      have hW1 := hW_const s₁ hs₁.1
      dsimp only [W] at hW1
      linarith
    · intro s hs
      have hq_deriv : ∀ σ ∈ Set.Icc s s₁,
          HasDerivAt (fun t => -(g t / y_sub t)) ((4 / 9 : ℝ) * ((y_sub σ) ^ 2)⁻¹) σ := by
        intro σ hσ
        have hσ_oo : σ ∈ Set.Ioo (0 : ℝ) s_conj :=
          ⟨lt_of_lt_of_le hs.1 hσ.1, lt_of_le_of_lt hσ.2 hs₁.2⟩
        have hys_ne : y_sub σ ≠ 0 := (hy_sub_pos σ hσ_oo).ne'
        have hdiv := ((hdg_at σ hσ_oo.1).hasDerivAt.div (hdy_sub σ hσ_oo.1).hasDerivAt hys_ne).neg
        have hWσ := hW_const σ hσ_oo.1
        dsimp only [W] at hWσ
        have halg : -((deriv g σ * y_sub σ - g σ * deriv y_sub σ) / (y_sub σ) ^ 2) =
            (4 / 9 : ℝ) * ((y_sub σ) ^ 2)⁻¹ := by
          have : -(deriv g σ * y_sub σ - g σ * deriv y_sub σ) = 4 / 9 := by linarith
          rw [← neg_div, this]; ring
        rwa [halg] at hdiv
      have hcont_inv : ContinuousOn (fun σ => ((y_sub σ) ^ 2)⁻¹) (Set.Icc s s₁) := by
        refine ((hy_sub_cd.continuousOn.mono fun (σ : ℝ) (hσ : σ ∈ Set.Icc s s₁) => lt_of_lt_of_le hs.1 hσ.1).pow 2).inv₀ ?_
        intro σ hσ
        exact pow_ne_zero 2 (hy_sub_pos σ ⟨lt_of_lt_of_le hs.1 hσ.1, lt_of_le_of_lt hσ.2 hs₁.2⟩).ne'
      have hftc : ∫ σ in s..s₁, (4 / 9 : ℝ) * ((y_sub σ) ^ 2)⁻¹ =
          -(g s₁ / y_sub s₁) - -(g s / y_sub s) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun σ hσ => hq_deriv σ (by rwa [Set.uIcc_of_le hs.2.le] at hσ))
          ((hcont_inv.const_mul (4 / 9 : ℝ)).intervalIntegrable_of_Icc hs.2.le)
      rw [intervalIntegral.integral_const_mul] at hftc
      have hys_pos : 0 < y_sub s := hy_sub_pos s ⟨hs.1, lt_trans hs.2 hs₁.2⟩
      have hys1_pos : 0 < y_sub s₁ := hy_sub_pos s₁ hs₁
      have hys_ne : y_sub s ≠ 0 := hys_pos.ne'
      have hys1_ne : y_sub s₁ ≠ 0 := hys1_pos.ne'
      have hy_eq : y s = (4 / 9 : ℝ) * y_sub s * y_sub s₁ * ∫ σ in s..s₁, ((y_sub σ) ^ 2)⁻¹ := by
        have h1 : (4 / 9 : ℝ) * ∫ σ in s..s₁, ((y_sub σ) ^ 2)⁻¹ =
            g s / y_sub s - g s₁ / y_sub s₁ := by linarith
        dsimp only [y]
        calc y_sub s₁ * g s - g s₁ * y_sub s
            = y_sub s * y_sub s₁ * (g s / y_sub s - g s₁ / y_sub s₁) := by field_simp
          _ = y_sub s * y_sub s₁ * ((4 / 9 : ℝ) * ∫ σ in s..s₁, ((y_sub σ) ^ 2)⁻¹) := by rw [h1]
          _ = (4 / 9 : ℝ) * y_sub s * y_sub s₁ * ∫ σ in s..s₁, ((y_sub σ) ^ 2)⁻¹ := by ring
      have hint_pos : 0 < ∫ σ in s..s₁, ((y_sub σ) ^ 2)⁻¹ :=
        intervalIntegral.integral_pos hs.2 hcont_inv
          (fun σ hσ => inv_nonneg.mpr (sq_nonneg _))
          ⟨s, ⟨le_rfl, hs.2.le⟩, inv_pos.mpr (sq_pos_of_pos hys_pos)⟩
      exact ⟨hy_eq, by change 0 < y s; rw [hy_eq]; positivity⟩
  · -- Part (4): Sharpness for `s₁ > s_conj`
    intro s₁ hs₁ c₁ c₂ _ hy_pos
    -- First prove `c₁ ≥ 0` from `0 < c₁ g(s) + c₂ y_sub(s)` and `g(s)/y_sub(s) → +∞` as `s ↓ 0`
    have hc1_nonneg : 0 ≤ c₁ := by
      by_contra hc1_neg
      push Not at hc1_neg
      have hev1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < min s₁ s_conj :=
        Filter.mem_of_superset (Ioo_mem_nhdsGT (lt_min (lt_trans hs_conj hs₁) hs_conj)) fun _ h => h.2
      have hev2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (-c₂) / c₁ + 1 < g s / y_sub s :=
        hdom.eventually (Filter.eventually_gt_atTop ((-c₂) / c₁ + 1))
      have hne : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
      rcases (hev1.and (hev2.and self_mem_nhdsWithin)).exists with ⟨s, hs_lt, hq_gt, hs_pos⟩
      have hys_pos : 0 < y_sub s := hy_sub_pos s ⟨hs_pos, lt_of_lt_of_le hs_lt (min_le_right _ _)⟩
      have hy_s : 0 < c₁ * g s + c₂ * y_sub s :=
        hy_pos s ⟨hs_pos, lt_of_lt_of_le hs_lt (min_le_left _ _)⟩
      have hdiv_pos : 0 < c₁ * (g s / y_sub s) + c₂ := by
        have : c₁ * (g s / y_sub s) + c₂ = (c₁ * g s + c₂ * y_sub s) / y_sub s := by
          have := hys_pos.ne'; field_simp
        rw [this]; exact div_pos hy_s hys_pos
      have hmul : c₁ * (g s / y_sub s) < c₁ * ((-c₂) / c₁ + 1) :=
        mul_lt_mul_of_neg_left hq_gt hc1_neg
      have hsimp : c₁ * ((-c₂) / c₁ + 1) = -c₂ + c₁ := by
        have := hc1_neg.ne; field_simp
      linarith
    -- Next show `deriv y_sub s_conj < 0` from `W(g, y_sub)(s_conj) = 4/9` and `y_sub > 0` on `(0, s_conj)`
    have hdy_conj_le : deriv y_sub s_conj ≤ 0 := by
      have hd := (hdy_sub s_conj hs_conj).hasDerivAt
      have hlim : Tendsto (slope y_sub s_conj)
          (𝓝[Set.Ioo (0 : ℝ) s_conj] s_conj) (𝓝 (deriv y_sub s_conj)) :=
        hd.tendsto_slope.mono_left (nhdsWithin_mono s_conj fun (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) s_conj) => hs.2.ne)
      have : NeBot (𝓝[Set.Ioo (0 : ℝ) s_conj] s_conj) := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hs_conj.ne]
        exact ⟨hs_conj.le, le_rfl⟩
      exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs => by
        rw [slope_def_field, hy_sub_zero, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos (hy_sub_pos s hs).le (by linarith [hs.2]))
    have hW_conj := hW_const s_conj hs_conj
    dsimp only [W] at hW_conj
    rw [hy_sub_zero, mul_zero, sub_zero] at hW_conj
    have hdy_conj_neg : deriv y_sub s_conj < 0 := by
      refine lt_of_le_of_ne hdy_conj_le fun h0 => ?_
      rw [h0, mul_zero] at hW_conj; norm_num at hW_conj
    -- Evaluate `W(y, y_sub)(s_conj)` two ways:
    -- `= c₁ W(g, y_sub)(s_conj) = (4/9) c₁ ≥ 0`, YET `= y(s_conj) * y_sub'(s_conj) < 0`!
    have hy_conj_pos : 0 < c₁ * g s_conj + c₂ * y_sub s_conj := hy_pos s_conj ⟨hs_conj, hs₁⟩
    rw [hy_sub_zero, mul_zero, add_zero] at hy_conj_pos
    have hprod_neg : (c₁ * g s_conj) * deriv y_sub s_conj < 0 :=
      mul_neg_of_pos_of_neg hy_conj_pos hdy_conj_neg
    have hprod_eq : (c₁ * g s_conj) * deriv y_sub s_conj = c₁ * (4 / 9 : ℝ) := by
      rw [mul_assoc, hW_conj]
    linarith

/-- Theorem 2(b), Step 3 (Exact 3D Langmuir–Blodgett ceiling and rigidity):
For any radial Sturm–Picone weight family `S` (`S.η = φ_LB^(3/4)`) whose weighted current
integral satisfies `I * wInt ≤ ∫_Ω S.W ‖J‖` with `wInt > 0`, every 3D cold-emission kinetic flow
obeys `I ≤ I_LB`, with deficit inequality and rigidity (`I = I_LB ⟹ ∇(φ^(3/4)/S.η) = 0` on `Ω`). -/
theorem thm_2b_lb_3d_ceiling (D : DiodeDomain) (P : PhysicalParams)
    (H : VacuumPotential D P.ε₀) (F : ColdKineticFlow D P)
    (S : SturmPiconeFamily D) (wInt : ℝ) (hwInt : 0 < wInt)
    (hslicing : F.I * wInt ≤ ∫ x in D.Ω, S.W x * ‖F.J x‖) :
    let I_LB : ℝ := (2 / 3 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) *
      S.anodeFlux * P.V ^ ((3 : ℝ) / 2) / wInt
    F.I + ((8 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) / wInt) *
      (∫ x in D.Ω, S.W x * (S.η x) ^ 2 *
        ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / S.η y) x‖ ^ 2) ≤ I_LB ∧
    F.I ≤ I_LB ∧
    (F.I = I_LB →
      (∀ x ∈ D.Ω, 0 < S.W x) →
      ContinuousOn (fun x => ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / S.η y) x‖ ^ 2) D.Ω →
      ∀ x ∈ D.Ω, grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / S.η y) x = 0) := by
  intro I_LB
  have hpot := lem_1_nonrel_potential_bounds D P H F
  have hJ_bd := lem_1_nonrel_J_bound D P H F
  have hlap_nonneg : ∀ x ∈ D.Ω, 0 ≤ laplacian3 F.φ x := fun x hx => by
    rw [F.gauss_law x hx, F.n_eq x hx]
    exact mul_nonneg (div_nonneg P.he.le P.hε₀.le) ENNReal.toReal_nonneg
  have ⟨hInt1, hInt2, hmaster⟩ := prop_1_master_weighted D P.hV S
    F.contOn_φ F.contDiff_φ F.contOn_grad_φ
    (fun x hx => (hpot x hx).1) hlap_nonneg F.φ_Γ₀ (fun x hx => (F.φ_Γ₁ x hx).le) F.φ_ΓN
    F.grad_φ_Γ₀_nonpos F.int_grad_φ_Γ₀ F.int_lap_φ F.int_grad_sq_φ
  have hconst_pos : 0 < P.ε₀ * Real.sqrt (2 * P.e / P.m) := by
    have := P.hε₀; have := P.he; have := P.hm; positivity
  have hInt_wJ : IntegrableOn (fun x => S.W x * ‖F.J x‖) D.Ω volume := by
    have hmeas : AEStronglyMeasurable (fun x => S.W x * ‖F.J x‖) (volume.restrict D.Ω) :=
      ((S.contDiff_W.continuousOn).mul (F.contOn_J.mono subset_closure).norm).aestronglyMeasurable
        D.isOpen_Ω.measurableSet
    refine (hInt1.const_mul (P.ε₀ * Real.sqrt (2 * P.e / P.m))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet] with x hx
    have hW0 := S.W_nonneg x hx
    rw [Real.norm_of_nonneg (mul_nonneg hW0 (norm_nonneg _))]
    calc S.W x * ‖F.J x‖
        ≤ S.W x * (P.ε₀ * Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * laplacian3 F.φ x) :=
          mul_le_mul_of_nonneg_left (hJ_bd x hx) hW0
      _ = P.ε₀ * Real.sqrt (2 * P.e / P.m) * (S.W x * Real.sqrt (F.φ x) * laplacian3 F.φ x) := by ring
  have hJ_int_le : ∫ x in D.Ω, S.W x * ‖F.J x‖ ≤
      P.ε₀ * Real.sqrt (2 * P.e / P.m) *
        ∫ x in D.Ω, S.W x * Real.sqrt (F.φ x) * laplacian3 F.φ x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hInt_wJ (hInt1.const_mul _) D.isOpen_Ω.measurableSet fun x hx => ?_
    calc S.W x * ‖F.J x‖
        ≤ S.W x * (P.ε₀ * Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * laplacian3 F.φ x) :=
          mul_le_mul_of_nonneg_left (hJ_bd x hx) (S.W_nonneg x hx)
      _ = P.ε₀ * Real.sqrt (2 * P.e / P.m) * (S.W x * Real.sqrt (F.φ x) * laplacian3 F.φ x) := by ring
  have hdef_int :
      F.I + ((8 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) / wInt) *
        (∫ x in D.Ω, S.W x * (S.η x) ^ 2 *
          ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / S.η y) x‖ ^ 2) ≤ I_LB := by
    have hcomb : (3 / 2 : ℝ) * (F.I * wInt) +
        (4 / 3 : ℝ) * (P.ε₀ * Real.sqrt (2 * P.e / P.m)) *
          (∫ x in D.Ω, S.W x * (S.η x) ^ 2 *
            ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / S.η y) x‖ ^ 2) ≤
        P.ε₀ * Real.sqrt (2 * P.e / P.m) * (S.anodeFlux * P.V ^ ((3 : ℝ) / 2)) := by
      have h1 := mul_le_mul_of_nonneg_left hmaster hconst_pos.le
      have h2 := le_trans hslicing hJ_int_le
      nlinarith
    have hfac : 0 < (3 / 2 : ℝ) * wInt := by positivity
    have hdiv := (le_div_iff₀ hfac).mpr (show (F.I + ((8 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) / wInt) *
        (∫ x in D.Ω, S.W x * (S.η x) ^ 2 *
          ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / S.η y) x‖ ^ 2)) * ((3 / 2 : ℝ) * wInt) ≤
        P.ε₀ * Real.sqrt (2 * P.e / P.m) * (S.anodeFlux * P.V ^ ((3 : ℝ) / 2)) by
      have hwne : wInt ≠ 0 := hwInt.ne'
      have heq : (F.I + ((8 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) / wInt) *
          (∫ x in D.Ω, S.W x * (S.η x) ^ 2 *
            ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / S.η y) x‖ ^ 2)) * ((3 / 2 : ℝ) * wInt) =
          (3 / 2 : ℝ) * (F.I * wInt) +
          (4 / 3 : ℝ) * (P.ε₀ * Real.sqrt (2 * P.e / P.m)) *
            (∫ x in D.Ω, S.W x * (S.η x) ^ 2 *
              ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / S.η y) x‖ ^ 2) := by
        field_simp; ring
      linarith)
    have hILB_eq : P.ε₀ * Real.sqrt (2 * P.e / P.m) * (S.anodeFlux * P.V ^ ((3 : ℝ) / 2)) /
        ((3 / 2 : ℝ) * wInt) = I_LB := by
      dsimp only [I_LB]; ring
    rwa [hILB_eq] at hdiv
  have hdef_nn : 0 ≤ ∫ x in D.Ω, S.W x * (S.η x) ^ 2 *
      ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / S.η y) x‖ ^ 2 :=
    setIntegral_nonneg D.isOpen_Ω.measurableSet fun x hx => by
      have := S.W_nonneg x hx; positivity
  have hI_le : F.I ≤ I_LB := by
    have : 0 ≤ ((8 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) / wInt) *
        (∫ x in D.Ω, S.W x * (S.η x) ^ 2 *
          ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / S.η y) x‖ ^ 2) := by
      have := P.hε₀; have := P.he; have := P.hm; positivity
    linarith
  refine ⟨hdef_int, hI_le, ?_⟩
  intro hEq hW_pos hcont_g x hx
  have hcoeff_pos : 0 < (8 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) / wInt := by
    have := P.hε₀; have := P.he; have := P.hm; positivity
  have hint_zero : ∫ y in D.Ω, S.W y * (S.η y) ^ 2 *
      ‖grad3 (fun z => (F.φ z) ^ ((3 : ℝ) / 4) / S.η z) y‖ ^ 2 = 0 := by
    have hle : ((8 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) / wInt) *
        (∫ y in D.Ω, S.W y * (S.η y) ^ 2 *
          ‖grad3 (fun z => (F.φ z) ^ ((3 : ℝ) / 4) / S.η z) y‖ ^ 2) ≤ 0 := by linarith
    have hle0 : ∫ y in D.Ω, S.W y * (S.η y) ^ 2 *
        ‖grad3 (fun z => (F.φ z) ^ ((3 : ℝ) / 4) / S.η z) y‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hle hcoeff_pos
    exact le_antisymm hle0 hdef_nn
  have hae : ∀ᵐ y ∂(volume.restrict D.Ω),
      S.W y * (S.η y) ^ 2 * ‖grad3 (fun z => (F.φ z) ^ ((3 : ℝ) / 4) / S.η z) y‖ ^ 2 = 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae
      (by filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet] with y hy
          have := S.W_nonneg y hy; positivity) hInt2).mp hint_zero
  have hcont_all : ContinuousOn (fun y => S.W y * (S.η y) ^ 2 *
      ‖grad3 (fun z => (F.φ z) ^ ((3 : ℝ) / 4) / S.η z) y‖ ^ 2) D.Ω :=
    ((S.contDiff_W.continuousOn).mul ((S.contDiff_η.continuousOn).pow 2)).mul hcont_g
  -- A continuous nonnegative function on open `D.Ω` that vanishes a.e. vanishes everywhere on `D.Ω`!
  have hpt0 : S.W x * (S.η x) ^ 2 *
      ‖grad3 (fun z => (F.φ z) ^ ((3 : ℝ) / 4) / S.η z) x‖ ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < S.W x * (S.η x) ^ 2 *
        ‖grad3 (fun z => (F.φ z) ^ ((3 : ℝ) / 4) / S.η z) x‖ ^ 2 :=
      lt_of_le_of_ne (by have := S.W_nonneg x hx; positivity) (Ne.symm hne)
    have hopen_pos : {y ∈ D.Ω | 0 < S.W y * (S.η y) ^ 2 *
        ‖grad3 (fun z => (F.φ z) ^ ((3 : ℝ) / 4) / S.η z) y‖ ^ 2} ∈ 𝓝 x := by
      have h1 : ∀ᶠ y in 𝓝[D.Ω] x, 0 < S.W y * (S.η y) ^ 2 *
          ‖grad3 (fun z => (F.φ z) ^ ((3 : ℝ) / 4) / S.η z) y‖ ^ 2 :=
        (hcont_all x hx).eventually (Ioi_mem_nhds hpos)
      rw [nhdsWithin_eq_nhds.mpr (D.isOpen_Ω.mem_nhds hx)] at h1
      exact Filter.inter_mem (D.isOpen_Ω.mem_nhds hx) h1
    rcases Metric.mem_nhds_iff.mp hopen_pos with ⟨r, hr_pos, hr_sub⟩
    have hball_pos : 0 < volume (Metric.ball x r) := Metric.measure_ball_pos volume x hr_pos
    have hzero_ball : volume (Metric.ball x r) = 0 := by
      have hsub_ae : Metric.ball x r ⊆
          D.Ω ∩ {y | S.W y * (S.η y) ^ 2 *
            ‖grad3 (fun z => (F.φ z) ^ ((3 : ℝ) / 4) / S.η z) y‖ ^ 2 ≠ 0} := fun y hy =>
        ⟨(hr_sub hy).1, (hr_sub hy).2.ne'⟩
      have hmeas0 : volume (D.Ω ∩ {y | S.W y * (S.η y) ^ 2 *
          ‖grad3 (fun z => (F.φ z) ^ ((3 : ℝ) / 4) / S.η z) y‖ ^ 2 ≠ 0}) = 0 := by
        rw [ae_iff, Measure.restrict_apply'] at hae
        · simpa [Set.inter_comm] using hae
        · exact D.isOpen_Ω.measurableSet
      exact measure_mono_null hsub_ae hmeas0
    exact hball_pos.ne' hzero_ball
  have hW_ne : S.W x ≠ 0 := (hW_pos x hx).ne'
  have hη_ne : (S.η x) ^ 2 ≠ 0 := pow_ne_zero 2 (S.η_pos x hx).ne'
  have hnorm_sq : ‖grad3 (fun z => (F.φ z) ^ ((3 : ℝ) / 4) / S.η z) x‖ ^ 2 = 0 := by
    rcases mul_eq_zero.mp hpt0 with h1 | h2
    · rcases mul_eq_zero.mp h1 with hW0 | hη0
      · exact absurd hW0 hW_ne
      · exact absurd hη0 hη_ne
    · exact h2
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)

end SpaceChargeLaw
