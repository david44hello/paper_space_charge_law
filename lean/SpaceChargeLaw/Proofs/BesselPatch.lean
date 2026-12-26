-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpaceChargeLaw.Proofs.CurvedLB
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Theorem 3, Corollary 1, and Appendix A.5: Modified-Bessel-1/6 Finite-Emitter-Patch Ceiling

Proves:
- Theorem 3 (`eq:bessel-kernel`, `eq:thm3`): exact modified-Bessel-`1/6` vertical mode `ψ_k(z)`,
  anode Wronskian slope `-ψ_k'(d)`, small-`k` limit `1/3 d^(-4/3)`, zero-mode integral
  `K̂_d(0) = (1/2) d^(2/3)`, and the finite-emitter-patch capacity ceiling `I(S₀)/I_CL(S₀) ≤ M[ρ]/A₀`.
- Appendix A.5 (`app:ms-proof`): complete pure-Mathlib proof from `v'' + (4/(3t)) v' + v = 0`
  that the half-wave integrals `A_m = ∫_{z_{m-1}}^{z_m} |v(t)| dt` satisfy `A_1 > A_2 > A_3 > ⋯`,
  forcing every partial integral `I_n = ∫_0^{z_n} v(t) dt > 0` (`c_n > 0`).
- Corollary 1(i): exact strip tail constant `m_s = 1 / j_{1/6,1}` and strip bound
  `I(S₀)/I_CL(S₀) ≤ 1 + (2 / j_{1/6,1}) (d / W)`.
- Corollary 1(ii): convex 3D patch Steiner parallel-body bound
  `I(S₀)/I_CL(S₀) ≤ (1 + λ P₀ d / A₀ + π λ² d² / A₀) / (1 - δ(λ))`.
-/

@[expose] public section

namespace SpaceChargeLaw

open MeasureTheory Filter Topology BigOperators

/-! ### 1. Theorem 3: Modified-Bessel-1/6 vertical mode, Wronskian slope, and capacity ceiling -/

/-- Exact modified-Bessel-`1/6` vertical mode `ψ_k(z)` (`eq:bessel-kernel`). -/
noncomputable def besselPsi (B : ModifiedBesselOneSixth) (d k z : ℝ) : ℝ :=
  (2 / Real.Gamma ((1 : ℝ) / 6)) * (k / 2) ^ ((1 : ℝ) / 6) * z ^ (-(1 : ℝ) / 6) *
    (B.bK (k * z) - (B.bK (k * d) / B.bI (k * d)) * B.bI (k * z))

lemma besselPsi_at_d (B : ModifiedBesselOneSixth) {d k : ℝ} (hd : 0 < d) (hk : 0 < k) :
    besselPsi B d k d = 0 := by
  unfold besselPsi
  have hI_ne : B.bI (k * d) ≠ 0 := (B.bI_pos (k * d) (mul_pos hk hd)).ne'
  rw [div_mul_cancel₀ _ hI_ne, sub_self, mul_zero]

/-- Exact anode slope `-ψ_k'(d)` via the modified Bessel Wronskian `I_{1/6} K_{1/6}' - I_{1/6}' K_{1/6} = -1/s`. -/
theorem hasDerivAt_besselPsi_at_d (B : ModifiedBesselOneSixth) {d k : ℝ}
    (hd : 0 < d) (hk : 0 < k) :
    HasDerivAt (besselPsi B d k)
      (-((2 / Real.Gamma ((1 : ℝ) / 6)) * (k / 2) ^ ((1 : ℝ) / 6) *
        d ^ (-(7 : ℝ) / 6) / B.bI (k * d))) d := by
  have hkd : 0 < k * d := mul_pos hk hd
  have hI_ne : B.bI (k * d) ≠ 0 := (B.bI_pos (k * d) hkd).ne'
  set C : ℝ := (2 / Real.Gamma ((1 : ℝ) / 6)) * (k / 2) ^ ((1 : ℝ) / 6)
  set g : ℝ → ℝ := fun z => B.bK (k * z) - (B.bK (k * d) / B.bI (k * d)) * B.bI (k * z)
  have hg_d : g d = 0 := by
    dsimp only [g]; rw [div_mul_cancel₀ _ hI_ne, sub_self]
  have hd_kz : HasDerivAt (fun z : ℝ => k * z) k d := by
    simpa using (hasDerivAt_id d).const_mul k
  have hd_g : HasDerivAt g (k * (deriv B.bK (k * d) -
      (B.bK (k * d) / B.bI (k * d)) * deriv B.bI (k * d))) d := by
    have hK := (B.diff_bK (k * d) hkd).hasDerivAt.comp d hd_kz
    have hI := (B.diff_bI (k * d) hkd).hasDerivAt.comp d hd_kz
    have hsub := hK.sub (hI.const_mul (B.bK (k * d) / B.bI (k * d)))
    have halg : deriv B.bK (k * d) * k -
        (B.bK (k * d) / B.bI (k * d)) * (deriv B.bI (k * d) * k) =
        k * (deriv B.bK (k * d) - (B.bK (k * d) / B.bI (k * d)) * deriv B.bI (k * d)) := by ring
    rwa [halg] at hsub
  have hg_val : k * (deriv B.bK (k * d) -
      (B.bK (k * d) / B.bI (k * d)) * deriv B.bI (k * d)) =
      -(1 / (d * B.bI (k * d))) := by
    have hW := B.wronskian (k * d) hkd
    have hk_ne : k ≠ 0 := hk.ne'
    have hd_ne : d ≠ 0 := hd.ne'
    have h1 : deriv B.bK (k * d) - (B.bK (k * d) / B.bI (k * d)) * deriv B.bI (k * d) =
        (B.bI (k * d) * deriv B.bK (k * d) - deriv B.bI (k * d) * B.bK (k * d)) / B.bI (k * d) := by
      field_simp
    rw [h1, hW]
    field_simp
  rw [hg_val] at hd_g
  have hd_zpow : HasDerivAt (fun z : ℝ => C * z ^ (-(1 : ℝ) / 6))
      (C * ((-(1 : ℝ) / 6) * d ^ (-(1 : ℝ) / 6 - 1))) d :=
    (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 6) (Or.inl hd.ne')).const_mul C
  have hprod : HasDerivAt (besselPsi B d k)
      (C * ((-(1 : ℝ) / 6) * d ^ (-(1 : ℝ) / 6 - 1)) * g d +
        C * d ^ (-(1 : ℝ) / 6) * -(1 / (d * B.bI (k * d)))) d := by
    have h1 := hd_zpow.mul hd_g
    have hfun : ((fun z : ℝ => C * z ^ (-(1 : ℝ) / 6)) * g) = besselPsi B d k := by
      funext z; unfold besselPsi; dsimp only [Pi.mul_apply, C, g]
    rwa [hfun] at h1
  rw [hg_d, mul_zero, zero_add] at hprod
  have hd_pow : d ^ (-(1 : ℝ) / 6) * d⁻¹ = d ^ (-(7 : ℝ) / 6) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hd]; congr 1; norm_num
  have hslope : C * d ^ (-(1 : ℝ) / 6) * -(1 / (d * B.bI (k * d))) =
      -(C * d ^ (-(7 : ℝ) / 6) / B.bI (k * d)) := by
    rw [← hd_pow]; field_simp
  rwa [hslope] at hprod

/-- Exact small-`k` anode slope limit: `-ψ_k'(d) → (1/3) d^(-4/3)` as `k ↓ 0`. -/
theorem tendsto_neg_deriv_besselPsi_at_d (B : ModifiedBesselOneSixth) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun k : ℝ => -deriv (besselPsi B d k) d) (𝓝[>] 0)
      (𝓝 ((1 / 3 : ℝ) * d ^ (-(4 : ℝ) / 3))) := by
  have hΓ16_pos : 0 < Real.Gamma ((1 : ℝ) / 6) := Real.Gamma_pos_of_pos (by norm_num)
  have hΓ76_eq : Real.Gamma ((7 : ℝ) / 6) = (1 / 6 : ℝ) * Real.Gamma ((1 : ℝ) / 6) := by
    rw [show (7 : ℝ) / 6 = (1 : ℝ) / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hΓ76_pos : 0 < Real.Gamma ((7 : ℝ) / 6) := by rw [hΓ76_eq]; positivity
  have hkd_tend : Tendsto (fun k : ℝ => k * d) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : Tendsto (fun k : ℝ => k * d) (𝓝 0) (𝓝 (0 * d)) :=
        (continuous_id.mul continuous_const).continuousAt.tendsto
      simpa using h1.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with k hk
      exact Set.mem_Ioi.mpr (mul_pos hk hd)
  have hratio : Tendsto (fun k : ℝ => B.bI (k * d) / (k * d / 2) ^ ((1 : ℝ) / 6)) (𝓝[>] 0)
      (𝓝 (1 / Real.Gamma ((7 : ℝ) / 6))) :=
    B.bI_small_arg.comp hkd_tend
  have hlim : Tendsto (fun k : ℝ =>
      ((2 / Real.Gamma ((1 : ℝ) / 6)) * d ^ (-(4 : ℝ) / 3)) /
        (B.bI (k * d) / (k * d / 2) ^ ((1 : ℝ) / 6))) (𝓝[>] 0)
      (𝓝 (((2 / Real.Gamma ((1 : ℝ) / 6)) * d ^ (-(4 : ℝ) / 3)) / (1 / Real.Gamma ((7 : ℝ) / 6)))) :=
    tendsto_const_nhds.div hratio (div_ne_zero one_ne_zero hΓ76_pos.ne')
  have htarget : ((2 / Real.Gamma ((1 : ℝ) / 6)) * d ^ (-(4 : ℝ) / 3)) /
      (1 / Real.Gamma ((7 : ℝ) / 6)) = (1 / 3 : ℝ) * d ^ (-(4 : ℝ) / 3) := by
    rw [hΓ76_eq]; field_simp; ring
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [(hasDerivAt_besselPsi_at_d B hd hk).deriv, neg_neg]
  have hkd_split : (k * d / 2) ^ ((1 : ℝ) / 6) = (k / 2) ^ ((1 : ℝ) / 6) * d ^ ((1 : ℝ) / 6) := by
    rw [show k * d / 2 = (k / 2) * d by ring, Real.mul_rpow (by have : 0 < k := hk; positivity) hd.le]
  have hd_comb : d ^ (-(4 : ℝ) / 3) * d ^ ((1 : ℝ) / 6) = d ^ (-(7 : ℝ) / 6) := by
    rw [← Real.rpow_add hd]; congr 1; norm_num
  have hI_ne : B.bI (k * d) ≠ 0 := (B.bI_pos (k * d) (mul_pos hk hd)).ne'
  rw [hkd_split]
  calc ((2 / Real.Gamma ((1 : ℝ) / 6)) * d ^ (-(4 : ℝ) / 3)) /
        (B.bI (k * d) / ((k / 2) ^ ((1 : ℝ) / 6) * d ^ ((1 : ℝ) / 6)))
      = (2 / Real.Gamma ((1 : ℝ) / 6)) * (k / 2) ^ ((1 : ℝ) / 6) *
          (d ^ (-(4 : ℝ) / 3) * d ^ ((1 : ℝ) / 6)) / B.bI (k * d) := by field_simp
    _ = (2 / Real.Gamma ((1 : ℝ) / 6)) * (k / 2) ^ ((1 : ℝ) / 6) *
          d ^ (-(7 : ℝ) / 6) / B.bI (k * d) := by rw [hd_comb]

/-- Exact zero-mode integral `K̂_d(0) = ∫_0^d (z^(-1/3) - d^(-1/3)) dz = (1/2) d^(2/3)`. -/
theorem integral_besselPsi_zero_mode {d : ℝ} (hd : 0 < d) :
    (∫ z in (0 : ℝ)..d, (z ^ (-(1 : ℝ) / 3) - d ^ (-(1 : ℝ) / 3))) = (1 / 2 : ℝ) * d ^ ((2 : ℝ) / 3) := by
  have hgt : (-1 : ℝ) < -(1 : ℝ) / 3 := by norm_num
  have hint : IntervalIntegrable (fun z : ℝ => z ^ (-(1 : ℝ) / 3)) volume 0 d :=
    intervalIntegral.intervalIntegrable_rpow' hgt
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
    integral_rpow (Or.inl hgt), intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [show -(1 : ℝ) / 3 + 1 = (2 : ℝ) / 3 by norm_num, Real.zero_rpow (by norm_num), sub_zero]
  have hd_mul : d * d ^ (-(1 : ℝ) / 3) = d ^ ((2 : ℝ) / 3) := by
    conv_lhs => lhs; rw [← Real.rpow_one d]
    rw [← Real.rpow_add hd]; congr 1; norm_num
  rw [hd_mul]; ring

/-- Theorem 3 (`eq:thm3`): Modified-Bessel-`1/6` finite-emitter-patch capacity ceiling.
If a strictly axial beam supported on `S₀ × (0, d)` (`I(S₀) = ∫_{S₀} J_z`) obeys the slab
Sturm–Picone anode bound with test measure `ρ ≥ 0` of mass `M_ρ ≥ 0` satisfying
`(K_d * ρ)(x) ≥ (1/2) d^(2/3)` on `S₀`, then `I(S₀) / I_CL(S₀) ≤ M_ρ / A₀`. -/
theorem thm_3_patch_capacity (P : PhysicalParams) {d A₀ Mρ I_S0 : ℝ}
    (hd : 0 < d) (hA₀ : 0 < A₀) (_hMρ : 0 ≤ Mρ)
    (S₀ : Set Point2) (hS₀_meas : MeasurableSet S₀)
    (Jz KdRho : Point2 → ℝ)
    (hI_eq : I_S0 = ∫ x in S₀, Jz x)
    (hInt_Jz : IntegrableOn Jz S₀ volume)
    (hInt_abs_Kd : IntegrableOn (fun x => |Jz x| * KdRho x) S₀ volume)
    (hcover : ∀ x ∈ S₀, (1 / 2 : ℝ) * d ^ ((2 : ℝ) / 3) ≤ KdRho x)
    (hmaster_slab :
      (3 / 2 : ℝ) * (1 / (P.ε₀ * Real.sqrt (2 * P.e / P.m))) *
        (∫ x in S₀, |Jz x| * KdRho x) ≤
      (1 / 3 : ℝ) * d ^ (-(4 : ℝ) / 3) * Mρ * P.V ^ ((3 : ℝ) / 2)) :
    I_S0 / I_CL P.ε₀ P.e P.m P.V d A₀ ≤ Mρ / A₀ := by
  have hconst_pos : 0 < P.ε₀ * Real.sqrt (2 * P.e / P.m) := by
    have := P.hε₀; have := P.he; have := P.hm; positivity
  have hICL_pos : 0 < I_CL P.ε₀ P.e P.m P.V d A₀ := by
    unfold I_CL J_CL
    have := P.hε₀; have := P.he; have := P.hm; have := P.hV; positivity
  have hI_le_abs : I_S0 ≤ ∫ x in S₀, |Jz x| := by
    rw [hI_eq]
    exact setIntegral_mono_on hInt_Jz hInt_Jz.norm hS₀_meas fun x _ => le_abs_self (Jz x)
  have hhalf_le : ((1 / 2 : ℝ) * d ^ ((2 : ℝ) / 3)) * (∫ x in S₀, |Jz x|) ≤
      ∫ x in S₀, |Jz x| * KdRho x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hInt_Jz.norm.const_mul _) hInt_abs_Kd hS₀_meas fun x hx => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hcover x hx) (abs_nonneg _)
  have hstep : (3 / 2 : ℝ) * (1 / (P.ε₀ * Real.sqrt (2 * P.e / P.m))) *
      (((1 / 2 : ℝ) * d ^ ((2 : ℝ) / 3)) * I_S0) ≤
      (1 / 3 : ℝ) * d ^ (-(4 : ℝ) / 3) * Mρ * P.V ^ ((3 : ℝ) / 2) := by
    have h1 : ((1 / 2 : ℝ) * d ^ ((2 : ℝ) / 3)) * I_S0 ≤ ∫ x in S₀, |Jz x| * KdRho x :=
      le_trans (mul_le_mul_of_nonneg_left hI_le_abs (by positivity)) hhalf_le
    have h2 : 0 ≤ (3 / 2 : ℝ) * (1 / (P.ε₀ * Real.sqrt (2 * P.e / P.m))) := by positivity
    exact le_trans (mul_le_mul_of_nonneg_left h1 h2) hmaster_slab
  -- Rearrange algebraically into `I_S0 ≤ I_CL * (Mρ / A₀)`
  have hI_bound : I_S0 ≤ I_CL P.ε₀ P.e P.m P.V d A₀ * (Mρ / A₀) := by
    unfold I_CL J_CL
    have hcoeff_pos : 0 < (3 / 4 : ℝ) * d ^ ((2 : ℝ) / 3) / (P.ε₀ * Real.sqrt (2 * P.e / P.m)) := by
      positivity
    have hstep' : ((3 / 4 : ℝ) * d ^ ((2 : ℝ) / 3) / (P.ε₀ * Real.sqrt (2 * P.e / P.m))) * I_S0 ≤
        (1 / 3 : ℝ) * d ^ (-(4 : ℝ) / 3) * Mρ * P.V ^ ((3 : ℝ) / 2) := by
      have heq0 : ((3 / 4 : ℝ) * d ^ ((2 : ℝ) / 3) / (P.ε₀ * Real.sqrt (2 * P.e / P.m))) * I_S0 =
          (3 / 2 : ℝ) * (1 / (P.ε₀ * Real.sqrt (2 * P.e / P.m))) *
            (((1 / 2 : ℝ) * d ^ ((2 : ℝ) / 3)) * I_S0) := by ring
      rwa [heq0]
    have hdiv := (le_div_iff₀' hcoeff_pos).mpr hstep'
    have hd_pow : d ^ (-(4 : ℝ) / 3) / d ^ ((2 : ℝ) / 3) = (d ^ 2)⁻¹ := by
      rw [← Real.rpow_sub hd, show -(4 : ℝ) / 3 - (2 : ℝ) / 3 = -(2 : ℝ) by norm_num,
        Real.rpow_neg hd.le, Real.rpow_two]
    have heq : (1 / 3 : ℝ) * d ^ (-(4 : ℝ) / 3) * Mρ * P.V ^ ((3 : ℝ) / 2) /
        ((3 / 4 : ℝ) * d ^ ((2 : ℝ) / 3) / (P.ε₀ * Real.sqrt (2 * P.e / P.m))) =
        (4 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) * (P.V ^ ((3 : ℝ) / 2) / d ^ 2) * A₀ *
          (Mρ / A₀) := by
      have hA_ne : A₀ ≠ 0 := hA₀.ne'
      have hd_ne : d ^ 2 ≠ 0 := pow_ne_zero 2 hd.ne'
      have hd23_ne : d ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hd _).ne'
      have hc_ne : P.ε₀ * Real.sqrt (2 * P.e / P.m) ≠ 0 := hconst_pos.ne'
      calc (1 / 3 : ℝ) * d ^ (-(4 : ℝ) / 3) * Mρ * P.V ^ ((3 : ℝ) / 2) /
            ((3 / 4 : ℝ) * d ^ ((2 : ℝ) / 3) / (P.ε₀ * Real.sqrt (2 * P.e / P.m)))
          = (4 / 9 : ℝ) * (P.ε₀ * Real.sqrt (2 * P.e / P.m)) *
              (d ^ (-(4 : ℝ) / 3) / d ^ ((2 : ℝ) / 3)) * Mρ * P.V ^ ((3 : ℝ) / 2) := by
            field_simp; ring
        _ = (4 / 9 : ℝ) * (P.ε₀ * Real.sqrt (2 * P.e / P.m)) *
              (d ^ 2)⁻¹ * Mρ * P.V ^ ((3 : ℝ) / 2) := by rw [hd_pow]
        _ = (4 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) * (P.V ^ ((3 : ℝ) / 2) / d ^ 2) * A₀ *
              (Mρ / A₀) := by field_simp
    rwa [heq] at hdiv
  exact (div_le_iff₀ hICL_pos).mpr (by linarith)

/-- Theorem 3 (`eq:thm3`), 3D kinetic form: derives the slab Sturm–Picone bound directly from
Proposition 1(2) (`prop_1_master_weighted`) and Lemma 1 (`lem_1_nonrel_potential_bounds`,
`lem_1_nonrel_J_bound`) for a cold kinetic flow `F` paired with a Sturm–Picone test family `S`
whose anode flux equals `(1/3) d^(-4/3) M_ρ` and whose vertical slicing covers `S₀` with
`(K_d * ρ)(x) ≥ (1/2) d^(2/3)`. -/
theorem thm_3_patch_capacity_3d (D : DiodeDomain) (P : PhysicalParams)
    (H : VacuumPotential D P.ε₀) (F : ColdKineticFlow D P)
    (S : SturmPiconeFamily D) {d A₀ Mρ : ℝ}
    (hd : 0 < d) (hA₀ : 0 < A₀) (hMρ : 0 ≤ Mρ)
    (S₀ : Set Point2) (hS₀_meas : MeasurableSet S₀)
    (Jz KdRho : Point2 → ℝ)
    (hI_eq : F.I = ∫ x in S₀, Jz x)
    (hInt_Jz : IntegrableOn Jz S₀ volume)
    (hInt_abs_Kd : IntegrableOn (fun x => |Jz x| * KdRho x) S₀ volume)
    (hcover : ∀ x ∈ S₀, (1 / 2 : ℝ) * d ^ ((2 : ℝ) / 3) ≤ KdRho x)
    (hflux : S.anodeFlux = (1 / 3 : ℝ) * d ^ (-(4 : ℝ) / 3) * Mρ)
    (hInt_WJ : IntegrableOn (fun x => S.W x * ‖F.J x‖) D.Ω volume)
    (hslicing : ∫ x in S₀, |Jz x| * KdRho x ≤ ∫ x in D.Ω, S.W x * ‖F.J x‖) :
    F.I / I_CL P.ε₀ P.e P.m P.V d A₀ ≤ Mρ / A₀ := by
  have hpot := lem_1_nonrel_potential_bounds D P H F
  have hJ := lem_1_nonrel_J_bound D P H F
  have hlap_nn : ∀ x ∈ D.Ω, 0 ≤ laplacian3 F.φ x := fun x hx => by
    rw [F.gauss_law x hx, F.n_eq x hx]
    exact mul_nonneg (div_nonneg P.he.le P.hε₀.le) ENNReal.toReal_nonneg
  have ⟨hInt1, _, hmaster⟩ := prop_1_master_weighted D P.hV S
    F.contOn_φ F.contDiff_φ F.contOn_grad_φ
    (fun x hx => (hpot x hx).1) hlap_nn F.φ_Γ₀ (fun x hx => (F.φ_Γ₁ x hx).le) F.φ_ΓN
    F.grad_φ_Γ₀_nonpos F.int_grad_φ_Γ₀ F.int_lap_φ F.int_grad_sq_φ
  have hdef_nn : 0 ≤ (4 / 3 : ℝ) * ∫ x in D.Ω, S.W x * (S.η x) ^ 2 *
      ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / S.η y) x‖ ^ 2 := by
    refine mul_nonneg (by norm_num) (setIntegral_nonneg D.isOpen_Ω.measurableSet fun x hx => ?_)
    have := S.W_nonneg x hx; positivity
  have hmaster1 : (3 / 2 : ℝ) * (∫ x in D.Ω, S.W x * Real.sqrt (F.φ x) * laplacian3 F.φ x) ≤
      (1 / 3 : ℝ) * d ^ (-(4 : ℝ) / 3) * Mρ * P.V ^ ((3 : ℝ) / 2) := by
    rw [hflux] at hmaster; linarith
  have hconst_pos : 0 < P.ε₀ * Real.sqrt (2 * P.e / P.m) := by
    have := P.hε₀; have := P.he; have := P.hm; positivity
  have hWJ_le : ∫ x in D.Ω, S.W x * ‖F.J x‖ ≤
      P.ε₀ * Real.sqrt (2 * P.e / P.m) *
        ∫ x in D.Ω, S.W x * Real.sqrt (F.φ x) * laplacian3 F.φ x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hInt_WJ (hInt1.const_mul _) D.isOpen_Ω.measurableSet fun x hx => ?_
    calc S.W x * ‖F.J x‖
        ≤ S.W x * (P.ε₀ * Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * laplacian3 F.φ x) :=
          mul_le_mul_of_nonneg_left (hJ x hx) (S.W_nonneg x hx)
      _ = P.ε₀ * Real.sqrt (2 * P.e / P.m) * (S.W x * Real.sqrt (F.φ x) * laplacian3 F.φ x) := by ring
  have hslab :
      (3 / 2 : ℝ) * (1 / (P.ε₀ * Real.sqrt (2 * P.e / P.m))) *
        (∫ x in S₀, |Jz x| * KdRho x) ≤
      (1 / 3 : ℝ) * d ^ (-(4 : ℝ) / 3) * Mρ * P.V ^ ((3 : ℝ) / 2) := by
    have h1 : (1 / (P.ε₀ * Real.sqrt (2 * P.e / P.m))) * (∫ x in S₀, |Jz x| * KdRho x) ≤
        ∫ x in D.Ω, S.W x * Real.sqrt (F.φ x) * laplacian3 F.φ x := by
      have h2 := le_trans hslicing hWJ_le
      rw [one_div, inv_mul_le_iff₀ hconst_pos]
      exact h2
    linarith
  exact thm_3_patch_capacity P hd hA₀ hMρ S₀ hS₀_meas Jz KdRho hI_eq hInt_Jz hInt_abs_Kd hcover hslab

/-! ### 2. Appendix A.5: Complete Proof of Positivity of Spectral Coefficients (`c_n > 0`) -/

private lemma app_a5_step_i (B : BesselOneSixthODE) :
    (∀ k ≥ 1,
      (B.z (k + 1)) ^ ((2 : ℝ) / 3) * |deriv B.v (B.z (k + 1))| <
        (B.z k) ^ ((2 : ℝ) / 3) * |deriv B.v (B.z k)|) ∧
    B.z 1 < Real.pi ∧
    (∀ k ≥ 1, (3 : ℝ) < B.z (k + 1) - B.z k) := by
  have hIoi : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
  have hz_pos : ∀ k ≥ 1, 0 < B.z k := fun k hk => by
    rw [← B.z_zero]; exact B.z_strictMono (Nat.pos_of_ne_zero (by omega))
  have hz_ge1 : ∀ k ≥ 1, (2.65 : ℝ) < B.z k := fun k hk => by
    rcases eq_or_lt_of_le hk with rfl | hgt
    · exact B.z_one_gt
    · exact lt_trans B.z_one_gt (B.z_strictMono hgt)
  have hdv : ∀ t > 0, DifferentiableAt ℝ B.v t := fun t ht =>
    (B.contDiff_v.differentiableOn (by decide) t ht).differentiableAt (hIoi.mem_nhds ht)
  have hd2v : ∀ t > 0, DifferentiableAt ℝ (deriv B.v) t := by
    have hcd1 : ContDiffOn ℝ 1 (deriv B.v) (Set.Ioi (0 : ℝ)) :=
      (B.contDiff_v.derivWithin hIoi.uniqueDiffOn (by decide)).congr
        fun s hs => (derivWithin_of_isOpen hIoi hs).symm
    exact fun t ht => (hcd1.differentiableOn (by decide) t ht).differentiableAt (hIoi.mem_nhds ht)
  -- Step (i): `u(t) = t^(2/3) v(t)` solves `u'' + (1 + 2/(9 t^2)) u = 0` on `(0, ∞)`
  let u : ℝ → ℝ := fun t => t ^ ((2 : ℝ) / 3) * B.v t
  let p : ℝ → ℝ := fun t => 1 + 2 / (9 * t ^ 2)
  have hdu_eq : ∀ t > 0, deriv u t =
      (2 / 3 : ℝ) * t ^ (-(1 : ℝ) / 3) * B.v t + t ^ ((2 : ℝ) / 3) * deriv B.v t := by
    intro t ht
    have hrp : HasDerivAt (fun s : ℝ => s ^ ((2 : ℝ) / 3)) ((2 / 3 : ℝ) * t ^ (-(1 : ℝ) / 3)) t := by
      have h := Real.hasDerivAt_rpow_const (p := (2 : ℝ) / 3) (Or.inl ht.ne')
      rwa [show (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 by norm_num] at h
    exact (hrp.mul (hdv t ht).hasDerivAt).deriv
  have hd2u_eq : ∀ t > 0, deriv (deriv u) t = -(p t * u t) := by
    intro t ht
    have heq : deriv u =ᶠ[𝓝 t] fun s =>
        (2 / 3 : ℝ) * s ^ (-(1 : ℝ) / 3) * B.v s + s ^ ((2 : ℝ) / 3) * deriv B.v s := by
      filter_upwards [hIoi.mem_nhds ht] with s hs; exact hdu_eq s hs
    rw [heq.deriv_eq]
    have h1 : HasDerivAt (fun s : ℝ => (2 / 3 : ℝ) * s ^ (-(1 : ℝ) / 3))
        ((2 / 3 : ℝ) * ((-(1 : ℝ) / 3) * t ^ (-(4 : ℝ) / 3))) t := by
      have h := Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 3) (Or.inl ht.ne')
      rw [show -(1 : ℝ) / 3 - 1 = -(4 : ℝ) / 3 by norm_num] at h
      exact h.const_mul (2 / 3 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => s ^ ((2 : ℝ) / 3)) ((2 / 3 : ℝ) * t ^ (-(1 : ℝ) / 3)) t := by
      have h := Real.hasDerivAt_rpow_const (p := (2 : ℝ) / 3) (Or.inl ht.ne')
      rwa [show (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 by norm_num] at h
    have htot : HasDerivAt (fun s =>
        (2 / 3 : ℝ) * s ^ (-(1 : ℝ) / 3) * B.v s + s ^ ((2 : ℝ) / 3) * deriv B.v s) _ t :=
      (h1.mul (hdv t ht).hasDerivAt).add (h2.mul (hd2v t ht).hasDerivAt)
    rw [htot.deriv]
    have hode := B.ode_v t ht
    have hddv : deriv (deriv B.v) t = -(4 / (3 * t)) * deriv B.v t - B.v t := by linarith
    rw [hddv]
    have hp1 : t ^ (-(4 : ℝ) / 3) = t ^ ((2 : ℝ) / 3) / t ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_sub ht]; congr 1; norm_num
    have hp2 : t ^ (-(1 : ℝ) / 3) = t ^ ((2 : ℝ) / 3) / t := by
      conv_rhs => rhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_sub ht]; congr 1; norm_num
    dsimp only [p, u]
    rw [hp1, hp2]
    have ht_ne : t ≠ 0 := ht.ne'
    field_simp; ring
  have hdu_at : ∀ t > 0, DifferentiableAt ℝ u t := fun t ht =>
    (Real.hasDerivAt_rpow_const (p := (2 : ℝ) / 3) (Or.inl ht.ne')).differentiableAt.mul (hdv t ht)
  have hd2u_at : ∀ t > 0, DifferentiableAt ℝ (deriv u) t := by
    intro t ht
    have heq : deriv u =ᶠ[𝓝 t] fun s =>
        (2 / 3 : ℝ) * s ^ (-(1 : ℝ) / 3) * B.v s + s ^ ((2 : ℝ) / 3) * deriv B.v s := by
      filter_upwards [hIoi.mem_nhds ht] with s hs; exact hdu_eq s hs
    have hd_rhs : DifferentiableAt ℝ (fun s =>
        (2 / 3 : ℝ) * s ^ (-(1 : ℝ) / 3) * B.v s + s ^ ((2 : ℝ) / 3) * deriv B.v s) t :=
      (((Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 3) (Or.inl ht.ne')).differentiableAt.const_mul _).mul
        (hdv t ht)).add
        ((Real.hasDerivAt_rpow_const (p := (2 : ℝ) / 3) (Or.inl ht.ne')).differentiableAt.mul (hd2v t ht))
    exact hd_rhs.congr_of_eventuallyEq heq
  -- Energy `E(t) = (u'(t))^2 + p(t) (u(t))^2` has `E'(t) = -(4 / (9 t^3)) u(t)^2 < 0` on `(z k, z (k+1))`
  let E : ℝ → ℝ := fun t => (deriv u t) ^ 2 + p t * (u t) ^ 2
  have hE_deriv : ∀ t > 0, HasDerivAt E (-(4 / (9 * t ^ 3)) * (u t) ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => (deriv u s) ^ 2) (2 * deriv u t * deriv (deriv u) t) t := by
      have h := (hd2u_at t ht).hasDerivAt.pow 2
      have : (2 : ℕ) * deriv u t ^ (2 - 1) * deriv (deriv u) t = 2 * deriv u t * deriv (deriv u) t := by
        simp
      rwa [this] at h
    have h2 : HasDerivAt (fun s => (u s) ^ 2) (2 * u t * deriv u t) t := by
      have h := (hdu_at t ht).hasDerivAt.pow 2
      have : (2 : ℕ) * u t ^ (2 - 1) * deriv u t = 2 * u t * deriv u t := by
        simp
      rwa [this] at h
    have hp_d : HasDerivAt p (-(4 / (9 * t ^ 3))) t := by
      have hinv : HasDerivAt (fun s : ℝ => (9 * s ^ 2)⁻¹)
          (-(9 * (2 * t)) / (9 * t ^ 2) ^ 2) t := by
        have h9 : HasDerivAt (fun s : ℝ => 9 * s ^ 2) (9 * (2 * t)) t := by
          simpa using (hasDerivAt_pow 2 t).const_mul 9
        exact h9.inv (by positivity)
      have h3 := (hinv.const_mul 2).const_add 1
      have hpeq : (fun s => 1 + 2 * (9 * s ^ 2)⁻¹) = p := by
        ext s; dsimp only [p]; ring
      rw [hpeq] at h3
      have hval : 2 * (-(9 * (2 * t)) / (9 * t ^ 2) ^ 2) = -(4 / (9 * t ^ 3)) := by
        have ht_ne : t ≠ 0 := ht.ne'; field_simp; ring
      rwa [hval] at h3
    have hsum := h1.add (hp_d.mul h2)
    rw [hd2u_eq t ht] at hsum
    have halg : 2 * deriv u t * -(p t * u t) +
        (-(4 / (9 * t ^ 3)) * u t ^ 2 + p t * (2 * u t * deriv u t)) =
        -(4 / (9 * t ^ 3)) * (u t) ^ 2 := by ring
    rwa [halg] at hsum
  -- Strict decrease of `a k = (z k)^(2/3) |v'(z k)|` for `k ≥ 1`
  have ha_strict : ∀ k ≥ 1,
      (B.z (k + 1)) ^ ((2 : ℝ) / 3) * |deriv B.v (B.z (k + 1))| <
        (B.z k) ^ ((2 : ℝ) / 3) * |deriv B.v (B.z k)| := by
    intro k hk
    have hzk_pos := hz_pos k hk
    have hlt := B.z_strictMono (Nat.lt_succ_self k)
    have hE_cont : ContinuousOn E (Set.Icc (B.z k) (B.z (k + 1))) := fun t ht =>
      (hE_deriv t (lt_of_lt_of_le hzk_pos ht.1)).continuousAt.continuousWithinAt
    have hE_anti : StrictAntiOn E (Set.Icc (B.z k) (B.z (k + 1))) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hE_cont fun t ht => ?_
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := lt_trans hzk_pos ht.1
      rw [(hE_deriv t ht_pos).deriv]
      have hv_ne : B.v t ≠ 0 := by
        have hs := B.v_sign k t ht
        split_ifs at hs <;> linarith
      have hu_ne : u t ≠ 0 := mul_ne_zero (Real.rpow_pos_of_pos ht_pos _).ne' hv_ne
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (sq_pos_of_ne_zero hu_ne)
    have hE_lt : E (B.z (k + 1)) < E (B.z k) :=
      hE_anti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    have hE_at : ∀ m ≥ 1, E (B.z m) = ((B.z m) ^ ((2 : ℝ) / 3) * |deriv B.v (B.z m)|) ^ 2 := by
      intro m hm
      have hzm_pos := hz_pos m hm
      dsimp only [E]
      have hum : u (B.z m) = 0 := by dsimp only [u]; rw [B.v_at_z m hm, mul_zero]
      rw [hum, zero_pow two_ne_zero, mul_zero, add_zero,
        hdu_eq (B.z m) hzm_pos, B.v_at_z m hm, mul_zero, zero_add, mul_pow, mul_pow, sq_abs]
    rw [hE_at k hk, hE_at (k + 1) (by omega)] at hE_lt
    nlinarith [mul_nonneg (Real.rpow_nonneg hzk_pos.le ((2 : ℝ) / 3)) (abs_nonneg (deriv B.v (B.z k))),
      mul_nonneg (Real.rpow_nonneg (hz_pos (k + 1) (by omega)).le ((2 : ℝ) / 3))
        (abs_nonneg (deriv B.v (B.z (k + 1))))]
  -- Prove `z 1 < Real.pi` via Sturm comparison of `u` against `sin t` on `(0, π)`!
  have hz1_lt_pi : B.z 1 < Real.pi := by
    by_contra hge; push Not at hge
    let W : ℝ → ℝ := fun t => deriv u t * Real.sin t - u t * Real.cos t
    have hW_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) Real.pi,
        HasDerivAt W (-(2 / (9 * t ^ 2)) * u t * Real.sin t) t := by
      intro t ht
      have h1 := (hd2u_at t ht.1).hasDerivAt.mul (Real.hasDerivAt_sin t)
      have h2 := (hdu_at t ht.1).hasDerivAt.mul (Real.hasDerivAt_cos t)
      have hsub := h1.sub h2
      rw [hd2u_eq t ht.1] at hsub
      have halg : -(p t * u t) * Real.sin t + deriv u t * Real.cos t -
          (deriv u t * Real.cos t + u t * -Real.sin t) =
          -(2 / (9 * t ^ 2)) * u t * Real.sin t := by dsimp only [p]; ring
      rwa [halg] at hsub
    have hW_tend0 : Tendsto W (𝓝[>] 0) (𝓝 0) := by
      have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          W t = (2 / 3 : ℝ) * B.v t * (Real.sin t / t ^ ((1 : ℝ) / 3)) +
            t ^ ((2 : ℝ) / 3) * (deriv B.v t * Real.sin t - B.v t * Real.cos t) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        dsimp only [W, u]
        rw [hdu_eq t ht, show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg (le_of_lt ht)]
        have h1 : t ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
        field_simp; ring
      have hsin_div : Tendsto (fun t : ℝ => Real.sin t / t ^ ((1 : ℝ) / 3)) (𝓝[>] 0) (𝓝 0) := by
        have hsq : Tendsto (fun t : ℝ => (Real.sin t / t) * t ^ ((2 : ℝ) / 3)) (𝓝[>] 0)
            (𝓝 (1 * 0)) := by
          have h1 : Tendsto (fun t : ℝ => Real.sin t / t) (𝓝[>] 0) (𝓝 1) := by
            have hd := Real.hasDerivAt_sin 0
            have ht0 := hd.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun (t : ℝ) (ht : t ∈ Set.Ioi 0) => ht.ne')
            simpa [Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using ht0
          have h2 : Tendsto (fun t : ℝ => t ^ ((2 : ℝ) / 3)) (𝓝[>] 0) (𝓝 0) := by
            have hc := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousAt (x := (0 : ℝ))
            have ht0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
            rwa [Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0)] at ht0
          exact h1.mul h2
        rw [mul_zero] at hsq
        refine hsq.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hpow : t ^ ((2 : ℝ) / 3) / t = (t ^ ((1 : ℝ) / 3))⁻¹ := by
          conv_lhs => rhs; rw [← Real.rpow_one t]
          rw [← Real.rpow_sub ht, show (2 : ℝ) / 3 - 1 = -((1 : ℝ) / 3) by norm_num,
            Real.rpow_neg ht.le]
        rw [div_mul_eq_mul_div, mul_div_assoc, show t ^ ((2 : ℝ) / 3) / t = (t ^ ((1 : ℝ) / 3))⁻¹ from hpow]
        ring
      have hv0 : Tendsto B.v (𝓝[>] 0) (𝓝 (B.v 0)) :=
        (B.contOn_v 0 le_rfl).mono_left (nhdsWithin_mono 0 fun (t : ℝ) (ht : t ∈ Set.Ioi 0) => le_of_lt ht)
      have hdv0 : Tendsto (deriv B.v) (𝓝[>] 0) (𝓝 (deriv B.v 0)) :=
        (B.contOn_deriv_v 0 le_rfl).mono_left (nhdsWithin_mono 0 fun (t : ℝ) (ht : t ∈ Set.Ioi 0) => le_of_lt ht)
      have ht23 : Tendsto (fun t : ℝ => t ^ ((2 : ℝ) / 3)) (𝓝[>] 0) (𝓝 0) := by
        have hc := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousAt (x := (0 : ℝ))
        have ht0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rwa [Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0)] at ht0
      have hterm1 : Tendsto (fun t => (2 / 3 : ℝ) * B.v t * (Real.sin t / t ^ ((1 : ℝ) / 3)))
          (𝓝[>] 0) (𝓝 ((2 / 3 : ℝ) * B.v 0 * 0)) :=
        (tendsto_const_nhds.mul hv0).mul hsin_div
      have hterm2 : Tendsto (fun t => t ^ ((2 : ℝ) / 3) * (deriv B.v t * Real.sin t - B.v t * Real.cos t))
          (𝓝[>] 0) (𝓝 (0 * (deriv B.v 0 * Real.sin 0 - B.v 0 * Real.cos 0))) :=
        ht23.mul ((hdv0.mul (Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).sub
          (hv0.mul (Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)))
      have hcomb := hterm1.add hterm2
      simp only [mul_zero, zero_mul, add_zero] at hcomb
      exact hcomb.congr' (by filter_upwards [heq] with t ht; exact ht.symm)
    -- `W` is strictly decreasing on `(0, π]` and `W(π) = u(π) ≥ 0`, contradicting `W(0⁺) = 0`!
    have hW_anti : StrictAntiOn W (Set.Ioc (0 : ℝ) Real.pi) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) ?_ ?_
      · intro t ht
        exact (((hd2u_at t ht.1).continuousAt.mul Real.continuous_sin.continuousAt).sub
          ((hdu_at t ht.1).continuousAt.mul Real.continuous_cos.continuousAt)).continuousWithinAt
      · intro t ht
        rw [interior_Ioc] at ht
        rw [(hW_deriv t ht).deriv]
        have hv_pos : 0 < B.v t := by
          have hs := B.v_sign 0 t ⟨by rw [B.z_zero]; exact ht.1, lt_of_lt_of_le ht.2 hge⟩
          simpa using hs
        have hu_pos : 0 < u t := mul_pos (Real.rpow_pos_of_pos ht.1 _) hv_pos
        have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
        have hcoeff_neg : -(2 / (9 * t ^ 2)) < 0 := neg_lt_zero.mpr (by have := ht.1; positivity)
        exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hcoeff_neg hu_pos) hsin_pos
    have hW_pi_nonneg : 0 ≤ W Real.pi := by
      dsimp only [W, u]
      rw [Real.sin_pi, Real.cos_pi, mul_zero, mul_neg_one, zero_sub, neg_neg]
      rcases eq_or_lt_of_le hge with hEq | hLt
      · rw [hEq, B.v_at_z 1 le_rfl, mul_zero]
      · have hs := B.v_sign 0 Real.pi ⟨by rw [B.z_zero]; exact Real.pi_pos, hLt⟩
        exact mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (by simpa using hs : 0 < B.v Real.pi).le
    have hhalf_lt : W Real.pi < W (Real.pi / 2) :=
      hW_anti ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨Real.pi_pos, le_rfl⟩
        (by linarith [Real.pi_pos])
    have hW_half_le0 : W (Real.pi / 2) ≤ 0 := by
      have hlim : Tendsto W (𝓝[Set.Ioo (0 : ℝ) (Real.pi / 2)] 0) (𝓝 0) :=
        hW_tend0.mono_left (nhdsWithin_mono 0 fun (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) => ht.1)
      have : NeBot (𝓝[Set.Ioo (0 : ℝ) (Real.pi / 2)] 0) := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by linarith [Real.pi_pos] : (0 : ℝ) ≠ Real.pi / 2)]
        exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
      exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) =>
        (hW_anti ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ht.2).le)
    linarith
  -- Sturm comparison on `[z k, z (k+1)]` (`k ≥ 1`): `3 < z (k+1) - z k`!
  have hgap : ∀ k ≥ 1, (3 : ℝ) < B.z (k + 1) - B.z k := by
    intro k hk
    by_contra hle; push Not at hle
    have hzk_gt : (2.65 : ℝ) < B.z k := hz_ge1 k hk
    have hzk_pos : 0 < B.z k := by linarith
    have hlt := B.z_strictMono (Nat.lt_succ_self k)
    let sgn : ℝ := if Even k then 1 else -1
    have hsgn_v : ∀ t ∈ Set.Ioo (B.z k) (B.z (k + 1)), 0 < sgn * B.v t := by
      intro t ht
      have hs := B.v_sign k t ht
      dsimp only [sgn]
      split_ifs at hs ⊢ <;> linarith
    let w : ℝ → ℝ := fun t => Real.sin ((Real.pi / 3) * (t - B.z k))
    let W : ℝ → ℝ := fun t => sgn * (deriv u t * w t - u t * deriv w t)
    have hdw : ∀ t, HasDerivAt w ((Real.pi / 3) * Real.cos ((Real.pi / 3) * (t - B.z k))) t := by
      intro t
      have h1 : HasDerivAt (fun s => (Real.pi / 3) * (s - B.z k)) (Real.pi / 3) t := by
        have h := ((hasDerivAt_id t).sub_const (B.z k)).const_mul (Real.pi / 3)
        simpa using h
      have h2 := (Real.hasDerivAt_sin ((Real.pi / 3) * (t - B.z k))).comp t h1
      have : Real.cos (Real.pi / 3 * (t - B.z k)) * (Real.pi / 3) =
          Real.pi / 3 * Real.cos (Real.pi / 3 * (t - B.z k)) := mul_comm _ _
      rwa [this] at h2
    have hW_deriv : ∀ t ∈ Set.Ioo (B.z k) (B.z (k + 1)),
        HasDerivAt W (((Real.pi / 3) ^ 2 - p t) * (sgn * u t) * w t) t := by
      intro t ht
      have ht_pos : 0 < t := lt_trans hzk_pos ht.1
      have hdw_eq : deriv w = fun s => (Real.pi / 3) * Real.cos ((Real.pi / 3) * (s - B.z k)) :=
        funext fun s => (hdw s).deriv
      have hd2w : HasDerivAt (deriv w) (-((Real.pi / 3) ^ 2 * w t)) t := by
        rw [hdw_eq]
        have h1 : HasDerivAt (fun s => (Real.pi / 3) * (s - B.z k)) (Real.pi / 3) t := by
          simpa using ((hasDerivAt_id t).sub_const (B.z k)).const_mul (Real.pi / 3)
        have h2 := ((Real.hasDerivAt_cos ((Real.pi / 3) * (t - B.z k))).comp t h1).const_mul (Real.pi / 3)
        dsimp only [w]
        have halg : (Real.pi / 3) * (-Real.sin ((Real.pi / 3) * (t - B.z k)) * (Real.pi / 3)) =
            -((Real.pi / 3) ^ 2 * Real.sin ((Real.pi / 3) * (t - B.z k))) := by ring
        rwa [halg] at h2
      have h1 := (hd2u_at t ht_pos).hasDerivAt.mul (hdw t)
      have h2 := (hdu_at t ht_pos).hasDerivAt.mul hd2w
      have hcomb := (h1.sub h2).const_mul sgn
      rw [hd2u_eq t ht_pos, (hdw t).deriv] at hcomb
      have halg : sgn * (-(p t * u t) * w t + deriv u t * ((Real.pi / 3) * Real.cos ((Real.pi / 3) * (t - B.z k))) -
          (deriv u t * ((Real.pi / 3) * Real.cos ((Real.pi / 3) * (t - B.z k))) + u t * -((Real.pi / 3) ^ 2 * w t))) =
          ((Real.pi / 3) ^ 2 - p t) * (sgn * u t) * w t := by ring
      rwa [halg] at hcomb
    have hW_cont : ContinuousOn W (Set.Icc (B.z k) (B.z (k + 1))) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hzk_pos ht.1
      have hdw_eq : deriv w = fun s => (Real.pi / 3) * Real.cos ((Real.pi / 3) * (s - B.z k)) :=
        funext fun s => (hdw s).deriv
      have h1 : ContinuousAt W t := by
        dsimp only [W]; rw [hdw_eq]
        exact continuousAt_const.mul
          (((hd2u_at t ht_pos).continuousAt.mul (hdw t).continuousAt).sub
            ((hdu_at t ht_pos).continuousAt.mul
              (continuousAt_const.mul (Real.continuous_cos.continuousAt.comp
                (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))))))
      exact h1.continuousWithinAt
    have hW_mono : StrictMonoOn W (Set.Icc (B.z k) (B.z (k + 1))) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hW_cont fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(hW_deriv t ht).deriv]
      have ht_gt : (2.65 : ℝ) < t := lt_trans hzk_gt ht.1
      have hp_lt : p t < (Real.pi / 3) ^ 2 := by
        have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
        have ht2 : (2.65 : ℝ) ^ 2 < t ^ 2 := by nlinarith
        have hdiv : 2 / (9 * t ^ 2) < 2 / (9 * (2.65 : ℝ) ^ 2) :=
          div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
        dsimp only [p]
        nlinarith
      have hsu_pos : 0 < sgn * u t := by
        dsimp only [u]; rw [← mul_assoc, mul_comm sgn, mul_assoc]
        exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (hsgn_v t ht)
      have hw_pos : 0 < w t := by
        dsimp only [w]
        apply Real.sin_pos_of_pos_of_lt_pi
        · exact mul_pos (by positivity) (by linarith [ht.1])
        · have : t - B.z k < 3 := by linarith [ht.2]
          nlinarith [Real.pi_pos]
      nlinarith [mul_pos hsu_pos hw_pos]
    have hW_lt : W (B.z k) < W (B.z (k + 1)) := hW_mono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    have hW_left : W (B.z k) = 0 := by
      dsimp only [W, w, u]
      rw [sub_self, mul_zero, Real.sin_zero, mul_zero, B.v_at_z k hk, mul_zero, zero_mul, sub_zero, mul_zero]
    have hW_right_le : W (B.z (k + 1)) ≤ 0 := by
      dsimp only [W, u]
      rw [B.v_at_z (k + 1) (by omega), mul_zero, zero_mul, sub_zero]
      have hw_nn : 0 ≤ w (B.z (k + 1)) := by
        dsimp only [w]
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · exact mul_nonneg (by positivity) (by linarith)
        · nlinarith [Real.pi_pos]
      have hsu'_le : sgn * deriv u (B.z (k + 1)) ≤ 0 := by
        have hd := ((hdu_at (B.z (k + 1)) (hz_pos (k + 1) (by omega))).hasDerivAt.const_mul sgn)
        have hlim : Tendsto (slope (fun t => sgn * u t) (B.z (k + 1)))
            (𝓝[Set.Ioo (B.z k) (B.z (k + 1))] (B.z (k + 1))) (𝓝 (sgn * deriv u (B.z (k + 1)))) :=
          hd.tendsto_slope.mono_left (nhdsWithin_mono _ fun (t : ℝ) (ht : t ∈ Set.Ioo (B.z k) (B.z (k + 1))) => ht.2.ne)
        have : NeBot (𝓝[Set.Ioo (B.z k) (B.z (k + 1))] (B.z (k + 1))) := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlt.ne]; exact ⟨hlt.le, le_rfl⟩
        exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => by
          have hu_end : sgn * u (B.z (k + 1)) = 0 := by dsimp only [u]; rw [B.v_at_z (k + 1) (by omega), mul_zero, mul_zero]
          rw [slope_def_field, hu_end, sub_zero]
          have hsu_p : 0 < sgn * u t := by
            dsimp only [u]; rw [← mul_assoc, mul_comm sgn, mul_assoc]
            exact mul_pos (Real.rpow_pos_of_pos (lt_trans hzk_pos ht.1) _) (hsgn_v t ht)
          exact div_nonpos_of_nonneg_of_nonpos hsu_p.le (by linarith [ht.2]))
      calc sgn * (deriv u (B.z (k + 1)) * w (B.z (k + 1)))
          = (sgn * deriv u (B.z (k + 1))) * w (B.z (k + 1)) := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hsu'_le hw_nn
    linarith
  exact ⟨ha_strict, hz1_lt_pi, hgap⟩

private lemma app_a5_step_iii (B : BesselOneSixthODE)
    (ha_strict : ∀ k ≥ 1,
      (B.z (k + 1)) ^ ((2 : ℝ) / 3) * |deriv B.v (B.z (k + 1))| <
        (B.z k) ^ ((2 : ℝ) / 3) * |deriv B.v (B.z k)|)
    (hz1_lt_pi : B.z 1 < Real.pi)
    (hgap : ∀ k ≥ 1, (3 : ℝ) < B.z (k + 1) - B.z k)
    (hAm_bounds : ∀ m ≥ 1,
      (|deriv B.v (B.z m)| + |deriv B.v (B.z (m + 1))|) / (1 + 4 / (3 * (B.z m) ^ 2)) ≤
        (∫ t in B.z m..B.z (m + 1), |B.v t|) ∧
      (∫ t in B.z m..B.z (m + 1), |B.v t|) ≤ |deriv B.v (B.z m)| + |deriv B.v (B.z (m + 1))|) :
    let A : ℕ → ℝ := fun m => ∫ t in B.z m..B.z (m + 1), |B.v t|
    A 1 < A 0 := by
  intro A
  have hIoi : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
  have hz_pos : ∀ k ≥ 1, 0 < B.z k := fun k hk => by
    rw [← B.z_zero]; exact B.z_strictMono (Nat.pos_of_ne_zero (by omega))
  have hz_ge1 : ∀ k ≥ 1, (2.65 : ℝ) < B.z k := fun k hk => by
    rcases eq_or_lt_of_le hk with rfl | hgt
    · exact B.z_one_gt
    · exact lt_trans B.z_one_gt (B.z_strictMono hgt)
  have hdv : ∀ t > 0, DifferentiableAt ℝ B.v t := fun t ht =>
    (B.contDiff_v.differentiableOn (by decide) t ht).differentiableAt (hIoi.mem_nhds ht)
  have hd2v : ∀ t > 0, DifferentiableAt ℝ (deriv B.v) t := by
    have hcd1 : ContDiffOn ℝ 1 (deriv B.v) (Set.Ioi (0 : ℝ)) :=
      (B.contDiff_v.derivWithin hIoi.uniqueDiffOn (by decide)).congr
        fun s hs => (derivWithin_of_isOpen hIoi hs).symm
    exact fun t ht => (hcd1.differentiableOn (by decide) t ht).differentiableAt (hIoi.mem_nhds ht)
  have hz1_pos := hz_pos 1 le_rfl
  have hz1_gt := B.z_one_gt
  -- `(t^(4/3) v')' = -t^(4/3) v < 0` on `(0, z 1)` → `v' < 0` on `(0, z 1)` → `0 < v(t) ≤ v(0)`
  have htv'_deriv : ∀ t > 0, HasDerivAt (fun s => s ^ ((4 : ℝ) / 3) * deriv B.v s)
      (-(t ^ ((4 : ℝ) / 3) * B.v t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => s ^ ((4 : ℝ) / 3)) ((4 / 3 : ℝ) * t ^ ((1 : ℝ) / 3)) t := by
      have h := Real.hasDerivAt_rpow_const (p := (4 : ℝ) / 3) (Or.inl ht.ne')
      rwa [show (4 : ℝ) / 3 - 1 = (1 : ℝ) / 3 by norm_num] at h
    have hprod := h1.mul (hd2v t ht).hasDerivAt
    have hode := B.ode_v t ht
    have hp : t ^ ((1 : ℝ) / 3) = t ^ ((4 : ℝ) / 3) / t := by
      conv_rhs => rhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_sub ht]; congr 1; norm_num
    have halg : (4 / 3 : ℝ) * t ^ ((1 : ℝ) / 3) * deriv B.v t + t ^ ((4 : ℝ) / 3) * deriv (deriv B.v) t =
        -(t ^ ((4 : ℝ) / 3) * B.v t) := by
      rw [hp]
      have h1 : deriv (deriv B.v) t = -(4 / (3 * t)) * deriv B.v t - B.v t := by linarith
      rw [h1]; field_simp [ht.ne']; ring
    rwa [halg] at hprod
  have htv'_cont : ContinuousOn (fun s => s ^ ((4 : ℝ) / 3) * deriv B.v s) (Set.Icc 0 (B.z 1)) :=
    (continuousOn_id.rpow_const fun _ _ => Or.inr (by norm_num)).mul
      (B.contOn_deriv_v.mono fun t ht => ht.1)
  have htv'_neg : ∀ t ∈ Set.Ioc (0 : ℝ) (B.z 1), t ^ ((4 : ℝ) / 3) * deriv B.v t < 0 := by
    intro t ht
    have hanti : StrictAntiOn (fun s => s ^ ((4 : ℝ) / 3) * deriv B.v s) (Set.Icc 0 (B.z 1)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) htv'_cont fun s hs => ?_
      rw [interior_Icc] at hs
      rw [(htv'_deriv s hs.1).deriv]
      have hv_pos : 0 < B.v s := by
        have := B.v_sign 0 s ⟨by rw [B.z_zero]; exact hs.1, hs.2⟩; simpa using this
      exact neg_lt_zero.mpr (mul_pos (Real.rpow_pos_of_pos hs.1 _) hv_pos)
    have h0 : (0 : ℝ) ^ ((4 : ℝ) / 3) * deriv B.v 0 = 0 := by
      rw [Real.zero_rpow (by norm_num), zero_mul]
    rw [← h0]
    exact hanti ⟨le_rfl, hz1_pos.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
  have hdv_neg : ∀ t ∈ Set.Ioc (0 : ℝ) (B.z 1), deriv B.v t < 0 := fun t ht =>
    (mul_neg_iff.mp (htv'_neg t ht)).resolve_right
      (not_and_of_not_left _ (not_lt.mpr (Real.rpow_pos_of_pos ht.1 _).le)) |>.2
  have hv_le_v0 : ∀ t ∈ Set.Icc (0 : ℝ) (B.z 1), B.v t ≤ B.v 0 := by
    have hanti : StrictAntiOn B.v (Set.Icc 0 (B.z 1)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (B.contOn_v.mono fun t ht => ht.1) fun s hs => ?_
      rw [interior_Icc] at hs
      exact hdv_neg s ⟨hs.1, hs.2.le⟩
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · exact le_rfl
    · exact (hanti ⟨le_rfl, hz1_pos.le⟩ ht hpos).le
  -- Integrate `(t^(4/3) v')' ≥ -v(0) t^(4/3)` → `v'(t) ≥ -(3/7) v(0) t` → `v(t) ≥ v(0)(1 - (3/14) t^2)` on `[0, 2]`
  have hdv_lb1 : ∀ t ∈ Set.Icc (0 : ℝ) (B.z 1), -(3 / 7 : ℝ) * B.v 0 * t ≤ deriv B.v t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [B.deriv_v_zero]
    · have hmono : MonotoneOn (fun s => s ^ ((4 : ℝ) / 3) * deriv B.v s + (3 / 7 : ℝ) * B.v 0 * s ^ ((7 : ℝ) / 3))
          (Set.Icc 0 (B.z 1)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
        · exact htv'_cont.add (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr (by norm_num)))
        · intro s hs
          rw [interior_Icc] at hs
          exact ((htv'_deriv s hs.1).add
            ((Real.hasDerivAt_rpow_const (p := (7 : ℝ) / 3) (Or.inl hs.1.ne')).const_mul _)).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          have hd7 : HasDerivAt (fun x : ℝ => (3 / 7 : ℝ) * B.v 0 * x ^ ((7 : ℝ) / 3))
              (B.v 0 * s ^ ((4 : ℝ) / 3)) s := by
            have h := (Real.hasDerivAt_rpow_const (p := (7 : ℝ) / 3) (Or.inl hs.1.ne')).const_mul ((3 / 7 : ℝ) * B.v 0)
            rw [show (7 : ℝ) / 3 - 1 = (4 : ℝ) / 3 by norm_num] at h
            have : (3 / 7 : ℝ) * B.v 0 * ((7 / 3 : ℝ) * s ^ ((4 : ℝ) / 3)) = B.v 0 * s ^ ((4 : ℝ) / 3) := by ring
            rwa [this] at h
          have hdsum : HasDerivAt (fun x => x ^ ((4 : ℝ) / 3) * deriv B.v x + (3 / 7 : ℝ) * B.v 0 * x ^ ((7 : ℝ) / 3))
              (-(s ^ ((4 : ℝ) / 3) * B.v s) + B.v 0 * s ^ ((4 : ℝ) / 3)) s := (htv'_deriv s hs.1).add hd7
          rw [hdsum.deriv]
          have hle := hv_le_v0 s ⟨hs.1.le, hs.2.le⟩
          have hp_nn : 0 ≤ s ^ ((4 : ℝ) / 3) := Real.rpow_nonneg hs.1.le _
          nlinarith
      have hge := hmono ⟨le_rfl, hz1_pos.le⟩ ht ht_pos.le
      simp only [Real.zero_rpow (by norm_num : (4 : ℝ) / 3 ≠ 0),
        Real.zero_rpow (by norm_num : (7 : ℝ) / 3 ≠ 0), zero_mul, mul_zero, add_zero] at hge
      have hpow : t ^ ((7 : ℝ) / 3) = t ^ ((4 : ℝ) / 3) * t := by
        conv_rhs => rhs; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht_pos]; congr 1; norm_num
      rw [hpow] at hge
      have ht43 : 0 < t ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos ht_pos _
      nlinarith
  have hv_lb : ∀ t ∈ Set.Icc (0 : ℝ) (B.z 1), B.v 0 * (1 - (3 / 14 : ℝ) * t ^ 2) ≤ B.v t := by
    intro t ht
    have hmono : MonotoneOn (fun s => B.v s - B.v 0 * (1 - (3 / 14 : ℝ) * s ^ 2)) (Set.Icc 0 (B.z 1)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · exact (B.contOn_v.mono fun (s : ℝ) (hs : s ∈ Set.Icc 0 (B.z 1)) => hs.1).sub
          (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul (continuousOn_pow 2))))
      · intro s hs
        rw [interior_Icc] at hs
        exact ((hdv s hs.1).sub ((differentiableAt_const _).mul
          ((differentiableAt_const _).sub ((differentiableAt_const _).mul (differentiableAt_id.pow 2))))).differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hq : HasDerivAt (fun x => B.v 0 * (1 - (3 / 14 : ℝ) * x ^ 2))
            (-(3 / 7 : ℝ) * B.v 0 * s) s := by
          have h1 := ((hasDerivAt_pow 2 s).const_mul (3 / 14 : ℝ)).const_sub 1 |>.const_mul (B.v 0)
          have : B.v 0 * -((3 / 14 : ℝ) * ((2 : ℕ) * s ^ (2 - 1))) = -(3 / 7 : ℝ) * B.v 0 * s := by
            norm_num; ring
          rwa [this] at h1
        have hsub : HasDerivAt (fun x => B.v x - B.v 0 * (1 - (3 / 14 : ℝ) * x ^ 2))
            (deriv B.v s - (-(3 / 7 : ℝ) * B.v 0 * s)) s := (hdv s hs.1).hasDerivAt.sub hq
        rw [hsub.deriv]
        linarith [hdv_lb1 s ⟨hs.1.le, hs.2.le⟩]
    have hge := hmono ⟨le_rfl, hz1_pos.le⟩ ht ht.1
    simp only [sq, mul_zero, sub_zero, mul_one, sub_self] at hge
    linarith
  -- Plug `hv_lb` back into `(t^(4/3) v')' = -t^(4/3) v` → `-v'(t)/t ≥ v(0)(3/7 - (9/182) t^2)` on `(0, 2]`
  have hneg_dv_div : ∀ t ∈ Set.Ioc (0 : ℝ) 2,
      B.v 0 * ((3 / 7 : ℝ) - (9 / 182 : ℝ) * t ^ 2) ≤ -deriv B.v t / t := by
    intro t ht
    have hmono : MonotoneOn (fun s => -(s ^ ((4 : ℝ) / 3) * deriv B.v s) -
        B.v 0 * ((3 / 7 : ℝ) * s ^ ((7 : ℝ) / 3) - (9 / 182 : ℝ) * s ^ ((13 : ℝ) / 3)))
        (Set.Icc 0 2) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · exact (htv'_cont.mono (Set.Icc_subset_Icc_right (by linarith))).neg.sub
          (continuousOn_const.mul ((continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr (by norm_num))).sub
            (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr (by norm_num)))))
      · intro s hs
        rw [interior_Icc] at hs
        exact ((htv'_deriv s hs.1).neg.sub
          ((((Real.hasDerivAt_rpow_const (p := (7 : ℝ) / 3) (Or.inl hs.1.ne')).const_mul (3 / 7 : ℝ)).sub
            ((Real.hasDerivAt_rpow_const (p := (13 : ℝ) / 3) (Or.inl hs.1.ne')).const_mul (9 / 182 : ℝ))).const_mul (B.v 0))).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have h1 := ((Real.hasDerivAt_rpow_const (p := (7 : ℝ) / 3) (Or.inl hs.1.ne')).const_mul (3 / 7 : ℝ))
        have h2 := ((Real.hasDerivAt_rpow_const (p := (13 : ℝ) / 3) (Or.inl hs.1.ne')).const_mul (9 / 182 : ℝ))
        have hsub : HasDerivAt (fun x => -(x ^ ((4 : ℝ) / 3) * deriv B.v x) -
            B.v 0 * ((3 / 7 : ℝ) * x ^ ((7 : ℝ) / 3) - (9 / 182 : ℝ) * x ^ ((13 : ℝ) / 3))) _ s :=
          (htv'_deriv s hs.1).neg.sub ((h1.sub h2).const_mul (B.v 0))
        rw [hsub.deriv]
        rw [show (7 : ℝ) / 3 - 1 = (4 : ℝ) / 3 by norm_num,
          show (13 : ℝ) / 3 - 1 = (10 : ℝ) / 3 by norm_num]
        have hp10 : s ^ ((10 : ℝ) / 3) = s ^ ((4 : ℝ) / 3) * s ^ 2 := by
          rw [← Real.rpow_two, ← Real.rpow_add hs.1]; congr 1; norm_num
        rw [hp10]
        have hvl := hv_lb s ⟨hs.1.le, by linarith [hs.2]⟩
        have hp43 : 0 ≤ s ^ ((4 : ℝ) / 3) := Real.rpow_nonneg hs.1.le _
        nlinarith
    have hge := hmono ⟨le_rfl, by norm_num⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
    simp only [Real.zero_rpow (by norm_num : (4 : ℝ) / 3 ≠ 0),
      Real.zero_rpow (by norm_num : (7 : ℝ) / 3 ≠ 0),
      Real.zero_rpow (by norm_num : (13 : ℝ) / 3 ≠ 0),
      zero_mul, mul_zero, neg_zero, sub_zero] at hge
    have hp7 : t ^ ((7 : ℝ) / 3) = t ^ ((4 : ℝ) / 3) * t := by
      conv_rhs => rhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht.1]; congr 1; norm_num
    have hp13 : t ^ ((13 : ℝ) / 3) = t ^ ((4 : ℝ) / 3) * t * t ^ 2 := by
      rw [← hp7, ← Real.rpow_two, ← Real.rpow_add ht.1]; congr 1; norm_num
    rw [hp7, hp13] at hge
    have ht43 : 0 < t ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos ht.1 _
    have hmul_pos : 0 < t ^ ((4 : ℝ) / 3) * t := mul_pos ht43 ht.1
    rw [le_div_iff₀ ht.1]
    nlinarith
  -- Lower bound `A 0 = ∫_0^{z 1} |v(t)| dt ≥ |v'(z 1)| + (88 / 91) * v(0)`!
  have hA0_lb : |deriv B.v (B.z 1)| + (88 / 91 : ℝ) * B.v 0 ≤ A 0 := by
    -- For every `ε ∈ (0, 2)`, integrate `v = -v'' - (4/(3t)) v'` over `[ε, z 1]`!
    have hstep_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) 2,
        |deriv B.v (B.z 1)| + deriv B.v ε +
          (4 / 3 : ℝ) * (∫ t in ε..2, B.v 0 * ((3 / 7 : ℝ) - (9 / 182 : ℝ) * t ^ 2)) ≤ A 0 := by
      intro ε hε
      have hε_lt : ε < B.z 1 := by linarith [hε.2]
      have hcont_v0 : ContinuousOn B.v (Set.Icc 0 (B.z 1)) := B.contOn_v.mono fun t ht => ht.1
      have hcont_v_abs : ContinuousOn (fun t => |B.v t|) (Set.Icc 0 (B.z 1)) := hcont_v0.abs
      have hA0_ge : ∫ t in ε..B.z 1, B.v t ≤ A 0 := by
        dsimp only [A]; rw [B.z_zero]
        have heq1 : ∫ t in ε..B.z 1, B.v t = ∫ t in ε..B.z 1, |B.v t| := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le hε_lt.le] at ht
          rcases eq_or_lt_of_le ht.2 with rfl | hlt1
          · rw [B.v_at_z 1 le_rfl, abs_zero]
          · have hs := B.v_sign 0 t ⟨by rw [B.z_zero]; linarith [hε.1, ht.1], hlt1⟩
            exact (abs_of_pos (by simpa using hs)).symm
        rw [heq1]
        have hsplit := (intervalIntegral.integral_add_adjacent_intervals
          ((hcont_v_abs.mono (Set.Icc_subset_Icc_right hε_lt.le)).intervalIntegrable_of_Icc (μ := volume) hε.1.le)
          ((hcont_v_abs.mono (Set.Icc_subset_Icc_left hε.1.le)).intervalIntegrable_of_Icc (μ := volume) hε_lt.le)).symm
        have hnn : 0 ≤ ∫ t in (0 : ℝ)..ε, |B.v t| :=
          intervalIntegral.integral_nonneg hε.1.le fun _ _ => abs_nonneg _
        linarith
      -- On `[ε, z 1]`, `v(t) = -v''(t) + (4/3)(-v'(t)/t)`
      have hcont_dd : ContinuousOn (fun t => -deriv (deriv B.v) t) (Set.Icc ε (B.z 1)) := by
        have h1 : ContinuousOn (fun t => (4 / (3 * t)) * deriv B.v t + B.v t) (Set.Icc ε (B.z 1)) :=
          ((continuousOn_const.div (continuousOn_const.mul continuousOn_id)
            (fun (t : ℝ) (ht : t ∈ Set.Icc ε (B.z 1)) =>
              mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) (lt_of_lt_of_le hε.1 ht.1).ne')).mul
            (B.contOn_deriv_v.mono fun (t : ℝ) (ht : t ∈ Set.Icc ε (B.z 1)) => le_trans hε.1.le ht.1)).add
            (B.contOn_v.mono fun (t : ℝ) (ht : t ∈ Set.Icc ε (B.z 1)) => le_trans hε.1.le ht.1)
        exact h1.congr fun t ht => by have := B.ode_v t (lt_of_lt_of_le hε.1 ht.1); linarith
      have hcont_t2 : ContinuousOn (fun t => (4 / 3 : ℝ) * (-deriv B.v t / t)) (Set.Icc ε (B.z 1)) :=
        continuousOn_const.mul ((B.contOn_deriv_v.mono fun (t : ℝ) (ht : t ∈ Set.Icc ε (B.z 1)) => le_trans hε.1.le ht.1).neg.div
          continuousOn_id (fun (t : ℝ) (ht : t ∈ Set.Icc ε (B.z 1)) => (lt_of_lt_of_le hε.1 ht.1).ne'))
      have hftc_dd : ∫ t in ε..B.z 1, -deriv (deriv B.v) t = -deriv B.v (B.z 1) - (-deriv B.v ε) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => by
            rw [Set.uIcc_of_le hε_lt.le] at ht
            exact (hd2v t (lt_of_lt_of_le hε.1 ht.1)).hasDerivAt.neg)
          (hcont_dd.intervalIntegrable_of_Icc hε_lt.le)
      have hsplit_v : ∫ t in ε..B.z 1, B.v t =
          (∫ t in ε..B.z 1, -deriv (deriv B.v) t) +
          (∫ t in ε..B.z 1, (4 / 3 : ℝ) * (-deriv B.v t / t)) := by
        rw [← intervalIntegral.integral_add (hcont_dd.intervalIntegrable_of_Icc hε_lt.le)
          (hcont_t2.intervalIntegrable_of_Icc hε_lt.le)]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hε_lt.le] at ht
        have hode := B.ode_v t (lt_of_lt_of_le hε.1 ht.1)
        have ht_ne : t ≠ 0 := (lt_of_lt_of_le hε.1 ht.1).ne'
        have : (4 / 3 : ℝ) * (-deriv B.v t / t) = -(4 / (3 * t)) * deriv B.v t := by field_simp
        linarith
      have ht2_ge : (4 / 3 : ℝ) * (∫ t in ε..2, B.v 0 * ((3 / 7 : ℝ) - (9 / 182 : ℝ) * t ^ 2)) ≤
          ∫ t in ε..B.z 1, (4 / 3 : ℝ) * (-deriv B.v t / t) := by
        have hsp := (intervalIntegral.integral_add_adjacent_intervals
          ((hcont_t2.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (μ := volume) hε.2.le)
          ((hcont_t2.mono (Set.Icc_subset_Icc_left hε.2.le)).intervalIntegrable_of_Icc (μ := volume) (by linarith))).symm
        have hnn2 : 0 ≤ ∫ t in (2 : ℝ)..B.z 1, (4 / 3 : ℝ) * (-deriv B.v t / t) :=
          intervalIntegral.integral_nonneg (by linarith) fun t ht => by
            have hd_n := hdv_neg t ⟨by linarith [ht.1], ht.2⟩
            exact mul_nonneg (by norm_num) (div_nonneg (by linarith) (by linarith [ht.1]))
        have hle_e2 : (4 / 3 : ℝ) * (∫ t in ε..2, B.v 0 * ((3 / 7 : ℝ) - (9 / 182 : ℝ) * t ^ 2)) ≤
            ∫ t in ε..2, (4 / 3 : ℝ) * (-deriv B.v t / t) := by
          rw [← intervalIntegral.integral_const_mul]
          have hpoly_c : ContinuousOn (fun t : ℝ => (4 / 3 : ℝ) * (B.v 0 * ((3 / 7 : ℝ) - (9 / 182 : ℝ) * t ^ 2)))
              (Set.Icc ε 2) :=
            continuousOn_const.mul (continuousOn_const.mul (continuousOn_const.sub
              (continuousOn_const.mul (continuousOn_pow 2))))
          refine intervalIntegral.integral_mono_on hε.2.le (hpoly_c.intervalIntegrable_of_Icc hε.2.le)
            ((hcont_t2.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc hε.2.le)
            fun t ht => mul_le_mul_of_nonneg_left
              (hneg_dv_div t ⟨lt_of_lt_of_le hε.1 ht.1, ht.2⟩) (by norm_num)
        linarith
      have habs_z1 : -deriv B.v (B.z 1) = |deriv B.v (B.z 1)| :=
        (abs_of_neg (hdv_neg (B.z 1) ⟨hz1_pos, le_rfl⟩)).symm
      linarith
    -- Pass `ε ↓ 0` in `hstep_eps`!
    have hpoly_int : ∀ ε : ℝ,
        ∫ t in ε..2, B.v 0 * ((3 / 7 : ℝ) - (9 / 182 : ℝ) * t ^ 2) =
          B.v 0 * ((3 / 7 : ℝ) * 2 - (3 / 182 : ℝ) * 2 ^ 3) -
          B.v 0 * ((3 / 7 : ℝ) * ε - (3 / 182 : ℝ) * ε ^ 3) := by
      intro ε
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => B.v 0 * ((3 / 7 : ℝ) * t - (3 / 182 : ℝ) * t ^ 3)) (fun t _ => ?_)
        ((continuous_const.mul (continuous_const.sub (continuous_const.mul (continuous_pow 2)))).intervalIntegrable _ _)
      have h1 := ((hasDerivAt_id t).const_mul (3 / 7 : ℝ)).sub ((hasDerivAt_pow 3 t).const_mul (3 / 182 : ℝ))
      have h2 := h1.const_mul (B.v 0)
      have halg : B.v 0 * ((3 / 7 : ℝ) * 1 - (3 / 182 : ℝ) * ((3 : ℕ) * t ^ (3 - 1))) =
          B.v 0 * ((3 / 7 : ℝ) - (9 / 182 : ℝ) * t ^ 2) := by push_cast; ring
      rwa [halg] at h2
    have hlim_lhs : Tendsto (fun ε : ℝ =>
        |deriv B.v (B.z 1)| + deriv B.v ε +
          (4 / 3 : ℝ) * (B.v 0 * ((3 / 7 : ℝ) * 2 - (3 / 182 : ℝ) * 2 ^ 3) -
            B.v 0 * ((3 / 7 : ℝ) * ε - (3 / 182 : ℝ) * ε ^ 3)))
        (𝓝[Set.Ioo (0 : ℝ) 2] 0)
        (𝓝 (|deriv B.v (B.z 1)| + (88 / 91 : ℝ) * B.v 0)) := by
      have hdv_lim : Tendsto (deriv B.v) (𝓝[Set.Ioo (0 : ℝ) 2] 0) (𝓝 0) := by
        have h0 : Tendsto (deriv B.v) (𝓝[Set.Ioo (0 : ℝ) 2] 0) (𝓝 (deriv B.v 0)) :=
          (B.contOn_deriv_v 0 le_rfl).mono_left (nhdsWithin_mono 0 fun (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 2) => ht.1.le)
        rwa [B.deriv_v_zero] at h0
      have hpoly_lim : Tendsto (fun ε : ℝ => B.v 0 * ((3 / 7 : ℝ) * ε - (3 / 182 : ℝ) * ε ^ 3))
          (𝓝[Set.Ioo (0 : ℝ) 2] 0) (𝓝 0) := by
        have hc : Continuous (fun ε : ℝ => B.v 0 * ((3 / 7 : ℝ) * ε - (3 / 182 : ℝ) * ε ^ 3)) :=
          continuous_const.mul ((continuous_const.mul continuous_id).sub (continuous_const.mul (continuous_pow 3)))
        have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 2))
        simpa using h0
      have hcomb := ((tendsto_const_nhds (x := |deriv B.v (B.z 1)|)).add hdv_lim).add
        ((tendsto_const_nhds (x := (4 / 3 : ℝ))).mul
          ((tendsto_const_nhds (x := B.v 0 * ((3 / 7 : ℝ) * 2 - (3 / 182 : ℝ) * 2 ^ 3))).sub hpoly_lim))
      have hval : |deriv B.v (B.z 1)| + 0 +
          (4 / 3 : ℝ) * (B.v 0 * ((3 / 7 : ℝ) * 2 - (3 / 182 : ℝ) * 2 ^ 3) - 0) =
          |deriv B.v (B.z 1)| + (88 / 91 : ℝ) * B.v 0 := by ring
      rwa [hval] at hcomb
    have : NeBot (𝓝[Set.Ioo (0 : ℝ) 2] 0) := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 2)]; norm_num
    exact le_of_tendsto hlim_lhs (eventually_nhdsWithin_of_forall fun ε hε => by
      rw [← hpoly_int ε]; exact hstep_eps ε hε)
  -- Energy `(v^2 + v'^2)' = -(8/(3t)) v'^2 < 0` on `(0, z 1)` → `|v'(z 1)| < v(0)`
  have hdv1_lt_v0 : |deriv B.v (B.z 1)| < B.v 0 := by
    let G : ℝ → ℝ := fun t => (B.v t) ^ 2 + (deriv B.v t) ^ 2
    have hG_cont : ContinuousOn G (Set.Icc 0 (B.z 1)) :=
      ((B.contOn_v.mono fun (t : ℝ) (ht : t ∈ Set.Icc 0 (B.z 1)) => ht.1).pow 2).add
        ((B.contOn_deriv_v.mono fun (t : ℝ) (ht : t ∈ Set.Icc 0 (B.z 1)) => ht.1).pow 2)
    have hG_anti : StrictAntiOn G (Set.Icc 0 (B.z 1)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hG_cont fun t ht => ?_
      rw [interior_Icc] at ht
      have h1 : HasDerivAt G (2 * B.v t * deriv B.v t + 2 * deriv B.v t * deriv (deriv B.v) t) t := by
        have ha : HasDerivAt (fun s => (B.v s) ^ 2) (2 * B.v t * deriv B.v t) t := by
          have h := (hdv t ht.1).hasDerivAt.pow 2
          have : (2 : ℕ) * B.v t ^ (2 - 1) * deriv B.v t = 2 * B.v t * deriv B.v t := by simp
          rwa [this] at h
        have hb : HasDerivAt (fun s => (deriv B.v s) ^ 2) (2 * deriv B.v t * deriv (deriv B.v) t) t := by
          have h := (hd2v t ht.1).hasDerivAt.pow 2
          have : (2 : ℕ) * deriv B.v t ^ (2 - 1) * deriv (deriv B.v) t = 2 * deriv B.v t * deriv (deriv B.v) t := by simp
          rwa [this] at h
        exact ha.add hb
      rw [h1.deriv]
      have hode := B.ode_v t ht.1
      have hval : 2 * B.v t * deriv B.v t + 2 * deriv B.v t * deriv (deriv B.v) t =
          -(8 / (3 * t)) * (deriv B.v t) ^ 2 := by
        have : deriv (deriv B.v) t = -(4 / (3 * t)) * deriv B.v t - B.v t := by linarith
        rw [this]; ring
      rw [hval]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by have := ht.1; positivity))
        (sq_pos_of_ne_zero (hdv_neg t ⟨ht.1, ht.2.le⟩).ne)
    have hlt := hG_anti ⟨le_rfl, hz1_pos.le⟩ ⟨hz1_pos.le, le_rfl⟩ hz1_pos
    dsimp only [G] at hlt
    rw [B.v_at_z 1 le_rfl, B.deriv_v_zero, zero_pow two_ne_zero, zero_add, add_zero] at hlt
    rw [← sq_abs (deriv B.v (B.z 1))] at hlt
    nlinarith [B.v_zero_pos, abs_nonneg (deriv B.v (B.z 1))]
  -- Finally bound `|v'(z 2)| < (z 1 / z 2)^(2/3) * v(0) < (88/91) * v(0)` → `A 1 ≤ |v'(z 1)| + |v'(z 2)| < A 0`!
  have hz2_gt : B.z 1 + 3 < B.z 2 := by linarith [hgap 1 le_rfl]
  have hz2_pos : 0 < B.z 2 := by linarith
  have ha_lt := ha_strict 1 le_rfl
  have hdv2_lt : |deriv B.v (B.z 2)| < (88 / 91 : ℝ) * B.v 0 := by
    have h1 : (B.z 2) ^ ((2 : ℝ) / 3) * |deriv B.v (B.z 2)| < (B.z 1) ^ ((2 : ℝ) / 3) * B.v 0 :=
      lt_trans ha_lt (mul_lt_mul_of_pos_left hdv1_lt_v0 (Real.rpow_pos_of_pos hz1_pos _))
    have hratio : (B.z 1) ^ ((2 : ℝ) / 3) < (88 / 91 : ℝ) * (B.z 2) ^ ((2 : ℝ) / 3) := by
      -- Cube both sides: `(z 1)^2 < (88/91)^3 * (z 2)^2`, since `z 1 < π < 3.15` and `z 2 > z 1 + 3`!
      have hpi : Real.pi < (3.15 : ℝ) := by linarith [Real.pi_lt_d2]
      have hsq_lt : (B.z 1) ^ 2 < ((88 / 91 : ℝ) ^ 3) * (B.z 2) ^ 2 := by
        have : (B.z 1) ^ 2 < (0.9 : ℝ) * (B.z 1 + 3) ^ 2 := by nlinarith
        have : (B.z 1 + 3) ^ 2 < (B.z 2) ^ 2 := by nlinarith
        nlinarith
      have hcube_l : ((B.z 1) ^ ((2 : ℝ) / 3)) ^ 3 = (B.z 1) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hz1_pos.le]; norm_num
      have hcube_r : ((88 / 91 : ℝ) * (B.z 2) ^ ((2 : ℝ) / 3)) ^ 3 = ((88 / 91 : ℝ) ^ 3) * (B.z 2) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((B.z 2) ^ ((2 : ℝ) / 3)), ← Real.rpow_mul hz2_pos.le]; norm_num
      by_contra hge; push Not at hge
      have h3 : ((88 / 91 : ℝ) * (B.z 2) ^ ((2 : ℝ) / 3)) ^ 3 ≤ ((B.z 1) ^ ((2 : ℝ) / 3)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hge 3
      rw [hcube_l, hcube_r] at h3; linarith
    have hprod := mul_lt_mul_of_pos_right hratio B.v_zero_pos
    have hlt2 : (B.z 2) ^ ((2 : ℝ) / 3) * |deriv B.v (B.z 2)| <
        (B.z 2) ^ ((2 : ℝ) / 3) * ((88 / 91 : ℝ) * B.v 0) := by linarith
    exact lt_of_mul_lt_mul_left hlt2 (Real.rpow_pos_of_pos hz2_pos _).le
  have hA1_ub := (hAm_bounds 1 le_rfl).2
  linarith

/-- Appendix A.5 (`app:ms-proof`): for `v(t) = t^(-1/6) J_{1/6}(t)` solving
`v'' + (4/(3t)) v' + v = 0`, the half-wave areas `A_m = ∫_{z_{m-1}}^{z_m} |v(t)| dt` are
strictly decreasing (`A_1 > A_2 > A_3 > ⋯`), so every partial integral `I_n = ∫_0^{z_n} v(t) dt > 0`. -/
theorem app_a5_spectral_positivity (B : BesselOneSixthODE) :
    let A : ℕ → ℝ := fun m => ∫ t in B.z m..B.z (m + 1), |B.v t|
    (∀ m : ℕ, 0 < A m) ∧
    (∀ m : ℕ, A (m + 1) < A m) ∧
    (∀ n ≥ 1, 0 < ∫ t in (0 : ℝ)..B.z n, B.v t) := by
  intro A
  have hIoi : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
  have hz_pos : ∀ k ≥ 1, 0 < B.z k := fun k hk => by
    rw [← B.z_zero]; exact B.z_strictMono (Nat.pos_of_ne_zero (by omega))
  have hz_ge1 : ∀ k ≥ 1, (2.65 : ℝ) < B.z k := fun k hk => by
    rcases eq_or_lt_of_le hk with rfl | hgt
    · exact B.z_one_gt
    · exact lt_trans B.z_one_gt (B.z_strictMono hgt)
  have hdv : ∀ t > 0, DifferentiableAt ℝ B.v t := fun t ht =>
    (B.contDiff_v.differentiableOn (by decide) t ht).differentiableAt (hIoi.mem_nhds ht)
  have hd2v : ∀ t > 0, DifferentiableAt ℝ (deriv B.v) t := by
    have hcd1 : ContDiffOn ℝ 1 (deriv B.v) (Set.Ioi (0 : ℝ)) :=
      (B.contDiff_v.derivWithin hIoi.uniqueDiffOn (by decide)).congr
        fun s hs => (derivWithin_of_isOpen hIoi hs).symm
    exact fun t ht => (hcd1.differentiableOn (by decide) t ht).differentiableAt (hIoi.mem_nhds ht)
  have ⟨ha_strict, hz1_lt_pi, hgap⟩ := app_a5_step_i B
  -- Positivity of every half-wave area `A m > 0`
  have hA_pos : ∀ m : ℕ, 0 < A m := by
    intro m
    have hlt := B.z_strictMono (Nat.lt_succ_self m)
    have hcont : ContinuousOn (fun t => |B.v t|) (Set.Icc (B.z m) (B.z (m + 1))) :=
      (B.contOn_v.mono fun (t : ℝ) (ht : t ∈ Set.Icc (B.z m) (B.z (m + 1))) =>
        le_trans (by rw [← B.z_zero]; exact B.z_strictMono.monotone (Nat.zero_le m)) ht.1).abs
    have hmid : (B.z m + B.z (m + 1)) / 2 ∈ Set.Ioo (B.z m) (B.z (m + 1)) := ⟨by linarith, by linarith⟩
    have hv_ne : B.v ((B.z m + B.z (m + 1)) / 2) ≠ 0 := by
      have hs := B.v_sign m _ hmid; split_ifs at hs <;> linarith
    exact intervalIntegral.integral_pos hlt hcont (fun _ _ => abs_nonneg _)
      ⟨(B.z m + B.z (m + 1)) / 2, ⟨hmid.1.le, hmid.2.le⟩, abs_pos.mpr hv_ne⟩
  -- Step (ii): Exact identity `∫_{z_m}^{z_{m+1}} (1 + 4/(3t^2)) |v(t)| dt = |v'(z_m)| + |v'(z_{m+1})|` for `m ≥ 1`
  have hAm_bounds : ∀ m ≥ 1,
      (|deriv B.v (B.z m)| + |deriv B.v (B.z (m + 1))|) / (1 + 4 / (3 * (B.z m) ^ 2)) ≤ A m ∧
      A m ≤ |deriv B.v (B.z m)| + |deriv B.v (B.z (m + 1))| := by
    intro m hm
    have hzm_pos := hz_pos m hm
    have hlt := B.z_strictMono (Nat.lt_succ_self m)
    let sgn : ℝ := if Even m then 1 else -1
    have hsgn_abs : ∀ t ∈ Set.Icc (B.z m) (B.z (m + 1)), |B.v t| = sgn * B.v t := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | h1
      · rw [B.v_at_z m hm, abs_zero, mul_zero]
      · rcases eq_or_lt_of_le ht.2 with rfl | h2
        · rw [B.v_at_z (m + 1) (by omega), abs_zero, mul_zero]
        · have hs := B.v_sign m t ⟨h1, h2⟩
          dsimp only [sgn]
          split_ifs at hs ⊢
          · rw [abs_of_pos hs, one_mul]
          · rw [abs_of_neg hs]; ring
    have hsgn_d_left : 0 ≤ sgn * deriv B.v (B.z m) := by
      have hd := (hdv (B.z m) hzm_pos).hasDerivAt.const_mul sgn
      have hlim : Tendsto (slope (fun t => sgn * B.v t) (B.z m))
          (𝓝[Set.Ioo (B.z m) (B.z (m + 1))] (B.z m)) (𝓝 (sgn * deriv B.v (B.z m))) :=
        hd.tendsto_slope.mono_left (nhdsWithin_mono _ fun (t : ℝ) (ht : t ∈ Set.Ioo (B.z m) (B.z (m + 1))) => ht.1.ne')
      have : NeBot (𝓝[Set.Ioo (B.z m) (B.z (m + 1))] (B.z m)) := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlt.ne]; exact ⟨le_rfl, hlt.le⟩
      exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => by
        rw [slope_def_field, B.v_at_z m hm, mul_zero, sub_zero, ← hsgn_abs t ⟨ht.1.le, ht.2.le⟩]
        exact div_nonneg (abs_nonneg _) (by linarith [ht.1]))
    have hsgn_d_right : sgn * deriv B.v (B.z (m + 1)) ≤ 0 := by
      have hd := (hdv (B.z (m + 1)) (hz_pos (m + 1) (by omega))).hasDerivAt.const_mul sgn
      have hlim : Tendsto (slope (fun t => sgn * B.v t) (B.z (m + 1)))
          (𝓝[Set.Ioo (B.z m) (B.z (m + 1))] (B.z (m + 1))) (𝓝 (sgn * deriv B.v (B.z (m + 1)))) :=
        hd.tendsto_slope.mono_left (nhdsWithin_mono _ fun (t : ℝ) (ht : t ∈ Set.Ioo (B.z m) (B.z (m + 1))) => ht.2.ne)
      have : NeBot (𝓝[Set.Ioo (B.z m) (B.z (m + 1))] (B.z (m + 1))) := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlt.ne]; exact ⟨hlt.le, le_rfl⟩
      exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => by
        rw [slope_def_field, B.v_at_z (m + 1) (by omega), mul_zero, sub_zero, ← hsgn_abs t ⟨ht.1.le, ht.2.le⟩]
        exact div_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (by linarith [ht.2]))
    -- Exact FTC on `F(t) = -sgn * (deriv v t + (4/(3t)) v t)`
    let F : ℝ → ℝ := fun t => -sgn * (deriv B.v t + (4 / (3 * t)) * B.v t)
    have hF_deriv : ∀ t ∈ Set.Icc (B.z m) (B.z (m + 1)),
        HasDerivAt F ((1 + 4 / (3 * t ^ 2)) * |B.v t|) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hzm_pos ht.1
      have h1 : HasDerivAt (fun s => 4 / (3 * s)) (-(4 / (3 * t ^ 2))) t := by
        have h3s : HasDerivAt (fun s : ℝ => 3 * s) 3 t := by simpa using (hasDerivAt_id t).const_mul 3
        have hinv : HasDerivAt (fun s : ℝ => 4 * (3 * s)⁻¹) (4 * (-3 / (3 * t) ^ 2)) t :=
          (h3s.inv (by positivity)).const_mul 4
        have heq : (fun s : ℝ => 4 * (3 * s)⁻¹) = fun s : ℝ => 4 / (3 * s) :=
          funext fun s => (div_eq_mul_inv 4 (3 * s)).symm
        rw [heq] at hinv
        have hval : 4 * (-3 / (3 * t) ^ 2) = -(4 / (3 * t ^ 2)) := by
          have := ht_pos.ne'; field_simp
        rwa [hval] at hinv
      have h2 := ((hd2v t ht_pos).hasDerivAt.add (h1.mul (hdv t ht_pos).hasDerivAt)).const_mul (-sgn)
      have hode := B.ode_v t ht_pos
      have hdd : deriv (deriv B.v) t + (4 / (3 * t)) * deriv B.v t = -B.v t := by linarith
      have halg : -sgn * (deriv (deriv B.v) t + (-(4 / (3 * t ^ 2)) * B.v t + 4 / (3 * t) * deriv B.v t)) =
          (1 + 4 / (3 * t ^ 2)) * (sgn * B.v t) := by
        have : deriv (deriv B.v) t + (-(4 / (3 * t ^ 2)) * B.v t + 4 / (3 * t) * deriv B.v t) =
            (deriv (deriv B.v) t + (4 / (3 * t)) * deriv B.v t) - (4 / (3 * t ^ 2)) * B.v t := by ring
        rw [this, hdd]; ring
      rw [halg, ← hsgn_abs t ht] at h2
      exact h2
    have hcont_w : ContinuousOn (fun t => (1 + 4 / (3 * t ^ 2)) * |B.v t|) (Set.Icc (B.z m) (B.z (m + 1))) :=
      (continuousOn_const.add (continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 2))
        (fun (t : ℝ) (ht : t ∈ Set.Icc (B.z m) (B.z (m + 1))) =>
          mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) (pow_ne_zero 2 (lt_of_lt_of_le hzm_pos ht.1).ne')))).mul
        ((B.contOn_v.mono fun (t : ℝ) (ht : t ∈ Set.Icc (B.z m) (B.z (m + 1))) => le_trans hzm_pos.le ht.1).abs)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hF_deriv t (by rwa [Set.uIcc_of_le hlt.le] at ht))
      (hcont_w.intervalIntegrable_of_Icc hlt.le)
    have hF_diff : F (B.z (m + 1)) - F (B.z m) = |deriv B.v (B.z m)| + |deriv B.v (B.z (m + 1))| := by
      dsimp only [F]
      rw [B.v_at_z m hm, B.v_at_z (m + 1) (by omega), mul_zero, mul_zero, add_zero, add_zero]
      have habs_m : |deriv B.v (B.z m)| = sgn * deriv B.v (B.z m) := by
        have h1 : |sgn * deriv B.v (B.z m)| = sgn * deriv B.v (B.z m) := abs_of_nonneg hsgn_d_left
        rw [abs_mul, show |sgn| = 1 by dsimp only [sgn]; split_ifs <;> norm_num, one_mul] at h1
        exact h1
      have habs_m1 : |deriv B.v (B.z (m + 1))| = -(sgn * deriv B.v (B.z (m + 1))) := by
        have h1 : |sgn * deriv B.v (B.z (m + 1))| = -(sgn * deriv B.v (B.z (m + 1))) :=
          abs_of_nonpos hsgn_d_right
        rw [abs_mul, show |sgn| = 1 by dsimp only [sgn]; split_ifs <;> norm_num, one_mul] at h1
        exact h1
      rw [habs_m, habs_m1]; ring
    rw [hF_diff] at hftc
    have hcont_abs : ContinuousOn (fun t => |B.v t|) (Set.Icc (B.z m) (B.z (m + 1))) :=
      (B.contOn_v.mono fun (t : ℝ) (ht : t ∈ Set.Icc (B.z m) (B.z (m + 1))) => le_trans hzm_pos.le ht.1).abs
    have hlower : A m ≤ ∫ t in B.z m..B.z (m + 1), (1 + 4 / (3 * t ^ 2)) * |B.v t| := by
      refine intervalIntegral.integral_mono_on hlt.le (hcont_abs.intervalIntegrable_of_Icc hlt.le)
        (hcont_w.intervalIntegrable_of_Icc hlt.le) fun t ht => ?_
      have : 0 ≤ 4 / (3 * t ^ 2) := by positivity
      nlinarith [abs_nonneg (B.v t)]
    have hupper : ∫ t in B.z m..B.z (m + 1), (1 + 4 / (3 * t ^ 2)) * |B.v t| ≤
        (1 + 4 / (3 * (B.z m) ^ 2)) * A m := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hlt.le (hcont_w.intervalIntegrable_of_Icc hlt.le)
        ((hcont_abs.const_mul _).intervalIntegrable_of_Icc hlt.le) fun t ht => ?_
      have hdiv : 4 / (3 * t ^ 2) ≤ 4 / (3 * (B.z m) ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [ht.1])
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    rw [hftc] at hlower hupper
    refine ⟨(div_le_iff₀' (by positivity)).mpr hupper, hlower⟩
  -- Step (ii) conclusion: `A (m + 1) < A m` for all `m ≥ 1`!
  have hA_dec_ge1 : ∀ m ≥ 1, A (m + 1) < A m := by
    intro m hm
    have hzm_gt : (2.65 : ℝ) < B.z m := hz_ge1 m hm
    have hzm_pos : 0 < B.z m := by linarith
    have hzm1_gt : B.z m + 3 < B.z (m + 1) := by linarith [hgap m hm]
    have hzm2_gt : B.z m + 6 < B.z (m + 2) := by linarith [hgap (m + 1) (by omega), hgap m hm]
    have hzm1_pos : 0 < B.z (m + 1) := by linarith
    have hzm2_pos : 0 < B.z (m + 2) := by linarith
    -- Express `|v'(z k)| = a_k * (z k)^(-2/3)` with `a_m > a_{m+1} > a_{m+2}`
    set am := (B.z m) ^ ((2 : ℝ) / 3) * |deriv B.v (B.z m)|
    set am1 := (B.z (m + 1)) ^ ((2 : ℝ) / 3) * |deriv B.v (B.z (m + 1))|
    set am2 := (B.z (m + 2)) ^ ((2 : ℝ) / 3) * |deriv B.v (B.z (m + 2))|
    have ha1 : am1 < am := ha_strict m hm
    have ha2 : am2 < am1 := ha_strict (m + 1) (by omega)
    have ham1_pos : 0 < am1 := by
      have hne : deriv B.v (B.z (m + 1)) ≠ 0 := by
        intro h0
        have hpos := hA_pos (m + 1)
        have hbd := (hAm_bounds (m + 1) (by omega)).2
        have ha2_lt : am2 < 0 := by
          have : am1 = 0 := by dsimp only [am1]; rw [h0, abs_zero, mul_zero]
          linarith
        have : 0 ≤ am2 := by positivity
        linarith
      exact mul_pos (Real.rpow_pos_of_pos hzm1_pos _) (abs_pos.mpr hne)
    have hdv_eq : ∀ k ≥ 1, |deriv B.v (B.z k)| =
        ((B.z k) ^ ((2 : ℝ) / 3) * |deriv B.v (B.z k)|) * (B.z k) ^ (-(2 : ℝ) / 3) := by
      intro k hk
      have hpos := hz_pos k hk
      rw [mul_assoc, mul_comm |deriv B.v (B.z k)|, ← mul_assoc, ← Real.rpow_add hpos,
        show (2 : ℝ) / 3 + -(2 : ℝ) / 3 = 0 by norm_num, Real.rpow_zero, one_mul]
    -- Elementary MVT lower bound on `x^(-2/3) - (x + 6)^(-2/3)` for `x = z m > 2.65`:
    have hmvt_step : ∀ y : ℝ, 0 < y →
        2 * (y + 3) ^ (-(5 : ℝ) / 3) ≤ y ^ (-(2 : ℝ) / 3) - (y + 3) ^ (-(2 : ℝ) / 3) := by
      intro y hy
      have hd : ∀ t ∈ Set.Icc y (y + 3),
          HasDerivAt (fun s : ℝ => -(s ^ (-(2 : ℝ) / 3))) ((2 / 3 : ℝ) * t ^ (-(5 : ℝ) / 3)) t := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hy ht.1
        have h := (Real.hasDerivAt_rpow_const (p := -(2 : ℝ) / 3) (Or.inl ht_pos.ne')).neg
        rw [show -(2 : ℝ) / 3 - 1 = -(5 : ℝ) / 3 by norm_num] at h
        have hneg : -(-(2 : ℝ) / 3 * t ^ (-(5 : ℝ) / 3)) = (2 / 3 : ℝ) * t ^ (-(5 : ℝ) / 3) := by ring
        rwa [hneg] at h
      have hcont : ContinuousOn (fun t : ℝ => (2 / 3 : ℝ) * t ^ (-(5 : ℝ) / 3)) (Set.Icc y (y + 3)) :=
        continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le hy ht.1).ne')
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hd t (by rwa [Set.uIcc_of_le (by linarith)] at ht))
        (hcont.intervalIntegrable_of_Icc (by linarith))
      have hge : ∫ _t in y..(y + 3), (2 / 3 : ℝ) * (y + 3) ^ (-(5 : ℝ) / 3) ≤
          ∫ t in y..(y + 3), (2 / 3 : ℝ) * t ^ (-(5 : ℝ) / 3) := by
        refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hcont.intervalIntegrable_of_Icc (by linarith)) fun t ht => ?_
        have hpow : (y + 3) ^ (-(5 : ℝ) / 3) ≤ t ^ (-(5 : ℝ) / 3) := by
          rw [show -(5 : ℝ) / 3 = -((5 : ℝ) / 3) by ring, Real.rpow_neg (by linarith),
            Real.rpow_neg (lt_of_lt_of_le hy ht.1).le]
          exact inv_anti₀ (Real.rpow_pos_of_pos (lt_of_lt_of_le hy ht.1) _)
            (Real.rpow_le_rpow (lt_of_lt_of_le hy ht.1).le ht.2 (by norm_num))
        exact mul_le_mul_of_nonneg_left hpow (by norm_num)
      rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hge
      linarith
    have hdiff_ge : (4 / (3 * (B.z m) ^ 2)) * ((B.z (m + 1)) ^ (-(2 : ℝ) / 3) + (B.z (m + 2)) ^ (-(2 : ℝ) / 3)) <
        (B.z m) ^ (-(2 : ℝ) / 3) - (B.z (m + 2)) ^ (-(2 : ℝ) / 3) := by
      have h1 := hmvt_step (B.z m) hzm_pos
      have h2 := hmvt_step (B.z m + 3) (by linarith)
      have hz2_pow : (B.z (m + 2)) ^ (-(2 : ℝ) / 3) ≤ (B.z m + 6) ^ (-(2 : ℝ) / 3) := by
        rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg hzm2_pos.le,
          Real.rpow_neg (by linarith)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_le_rpow (by linarith) hzm2_gt.le (by norm_num))
      have hz1_pow : (B.z (m + 1)) ^ (-(2 : ℝ) / 3) ≤ (B.z m + 3) ^ (-(2 : ℝ) / 3) := by
        rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg hzm1_pos.le,
          Real.rpow_neg (by linarith)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_le_rpow (by linarith) hzm1_gt.le (by norm_num))
      have hc1 : 4 / (3 * (B.z m) ^ 2) < 2 / (B.z m + 3) := by
        rw [div_lt_div_iff₀ (by positivity) (by linarith)]; nlinarith
      have hc2 : 4 / (3 * (B.z m) ^ 2) < 2 / (B.z m + 6) := by
        rw [div_lt_div_iff₀ (by positivity) (by linarith)]; nlinarith
      have hp_split1 : 2 * (B.z m + 3) ^ (-(5 : ℝ) / 3) = (2 / (B.z m + 3)) * (B.z m + 3) ^ (-(2 : ℝ) / 3) := by
        rw [show 2 / (B.z m + 3) * (B.z m + 3) ^ (-(2 : ℝ) / 3) =
            2 * ((B.z m + 3) ^ (-(2 : ℝ) / 3) / (B.z m + 3)) by ring]
        congr 1
        conv_rhs => rhs; rw [← Real.rpow_one (B.z m + 3)]
        rw [← Real.rpow_sub (by linarith)]; congr 1; norm_num
      have hp_split2 : 2 * (B.z m + 6) ^ (-(5 : ℝ) / 3) = (2 / (B.z m + 6)) * (B.z m + 6) ^ (-(2 : ℝ) / 3) := by
        rw [show 2 / (B.z m + 6) * (B.z m + 6) ^ (-(2 : ℝ) / 3) =
            2 * ((B.z m + 6) ^ (-(2 : ℝ) / 3) / (B.z m + 6)) by ring]
        congr 1
        conv_rhs => rhs; rw [← Real.rpow_one (B.z m + 6)]
        rw [← Real.rpow_sub (by linarith)]; congr 1; norm_num
      have hterm1 : (4 / (3 * (B.z m) ^ 2)) * (B.z (m + 1)) ^ (-(2 : ℝ) / 3) <
          2 * (B.z m + 3) ^ (-(5 : ℝ) / 3) := by
        rw [hp_split1]
        calc (4 / (3 * (B.z m) ^ 2)) * (B.z (m + 1)) ^ (-(2 : ℝ) / 3)
            ≤ (4 / (3 * (B.z m) ^ 2)) * (B.z m + 3) ^ (-(2 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_left hz1_pow (by positivity)
          _ < (2 / (B.z m + 3)) * (B.z m + 3) ^ (-(2 : ℝ) / 3) :=
              mul_lt_mul_of_pos_right hc1 (Real.rpow_pos_of_pos (by linarith) _)
      have hterm2 : (4 / (3 * (B.z m) ^ 2)) * (B.z (m + 2)) ^ (-(2 : ℝ) / 3) <
          2 * (B.z m + 6) ^ (-(5 : ℝ) / 3) := by
        rw [hp_split2]
        calc (4 / (3 * (B.z m) ^ 2)) * (B.z (m + 2)) ^ (-(2 : ℝ) / 3)
            ≤ (4 / (3 * (B.z m) ^ 2)) * (B.z m + 6) ^ (-(2 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_left hz2_pow (by positivity)
          _ < (2 / (B.z m + 6)) * (B.z m + 6) ^ (-(2 : ℝ) / 3) :=
              mul_lt_mul_of_pos_right hc2 (Real.rpow_pos_of_pos (by linarith) _)
      have hsum_mvt : 2 * (B.z m + 3) ^ (-(5 : ℝ) / 3) + 2 * (B.z m + 6) ^ (-(5 : ℝ) / 3) ≤
          (B.z m) ^ (-(2 : ℝ) / 3) - (B.z m + 6) ^ (-(2 : ℝ) / 3) := by
        rw [show B.z m + 3 + 3 = B.z m + 6 by ring] at h2; linarith
      linarith
    have hAm_lb := (hAm_bounds m hm).1
    have hAm1_ub := (hAm_bounds (m + 1) (by omega)).2
    have hnum : (1 + 4 / (3 * (B.z m) ^ 2)) * (|deriv B.v (B.z (m + 1))| + |deriv B.v (B.z (m + 2))|) <
        |deriv B.v (B.z m)| + |deriv B.v (B.z (m + 1))| := by
      rw [hdv_eq m hm, hdv_eq (m + 1) (by omega), hdv_eq (m + 2) (by omega)]
      have hLHS_le : (4 / (3 * (B.z m) ^ 2)) * (am1 * (B.z (m + 1)) ^ (-(2 : ℝ) / 3) +
            am2 * (B.z (m + 2)) ^ (-(2 : ℝ) / 3)) ≤
          am1 * ((4 / (3 * (B.z m) ^ 2)) * ((B.z (m + 1)) ^ (-(2 : ℝ) / 3) + (B.z (m + 2)) ^ (-(2 : ℝ) / 3))) := by
        have : am2 * (B.z (m + 2)) ^ (-(2 : ℝ) / 3) ≤ am1 * (B.z (m + 2)) ^ (-(2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right ha2.le (Real.rpow_nonneg hzm2_pos.le _)
        have hpos : 0 ≤ 4 / (3 * (B.z m) ^ 2) := by positivity
        nlinarith
      have hRHS_gt : am1 * ((B.z m) ^ (-(2 : ℝ) / 3) - (B.z (m + 2)) ^ (-(2 : ℝ) / 3)) <
          am * (B.z m) ^ (-(2 : ℝ) / 3) - am2 * (B.z (m + 2)) ^ (-(2 : ℝ) / 3) := by
        have h1 : am1 * (B.z m) ^ (-(2 : ℝ) / 3) < am * (B.z m) ^ (-(2 : ℝ) / 3) :=
          mul_lt_mul_of_pos_right ha1 (Real.rpow_pos_of_pos hzm_pos _)
        have h2 : am2 * (B.z (m + 2)) ^ (-(2 : ℝ) / 3) < am1 * (B.z (m + 2)) ^ (-(2 : ℝ) / 3) :=
          mul_lt_mul_of_pos_right ha2 (Real.rpow_pos_of_pos hzm2_pos _)
        linarith
      have hmid := mul_lt_mul_of_pos_left hdiff_ge ham1_pos
      linarith
    have hlt_div : |deriv B.v (B.z (m + 1))| + |deriv B.v (B.z (m + 2))| <
        (|deriv B.v (B.z m)| + |deriv B.v (B.z (m + 1))|) / (1 + 4 / (3 * (B.z m) ^ 2)) :=
      (lt_div_iff₀' (by positivity)).mpr hnum
    linarith
  have hA0_gt_A1 : A 1 < A 0 := app_a5_step_iii B ha_strict hz1_lt_pi hgap hAm_bounds
  have hA_dec : ∀ m : ℕ, A (m + 1) < A m := fun m => by
    cases m with
    | zero => exact hA0_gt_A1
    | succ k => exact hA_dec_ge1 (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  refine ⟨hA_pos, hA_dec, ?_⟩
  -- Deduce `∫_0^{z n} v(t) dt > 0` for all `n ≥ 1` from the alternating strictly decreasing sum!
  have hInt_eq_sum : ∀ n : ℕ,
      ∫ t in (0 : ℝ)..B.z n, B.v t = ∑ m ∈ Finset.range n, (-1 : ℝ) ^ m * A m := by
    intro n
    induction n with
    | zero => simp [B.z_zero]
    | succ k ih =>
      have hcont_all : ContinuousOn B.v (Set.Icc 0 (B.z (k + 1))) := B.contOn_v.mono fun t ht => ht.1
      have hzk_le : B.z k ≤ B.z (k + 1) := (B.z_strictMono (Nat.lt_succ_self k)).le
      have hzk_nn : 0 ≤ B.z k := by rw [← B.z_zero]; exact B.z_strictMono.monotone (Nat.zero_le k)
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        ((hcont_all.mono (Set.Icc_subset_Icc_right hzk_le)).intervalIntegrable_of_Icc (μ := volume) hzk_nn)
        ((hcont_all.mono (Set.Icc_subset_Icc_left hzk_nn)).intervalIntegrable_of_Icc (μ := volume) hzk_le)).symm
      rw [hsplit, ih, Finset.sum_range_succ]
      congr 1
      dsimp only [A]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hzk_le] at ht
      rcases eq_or_lt_of_le ht.1 with rfl | h1
      · cases k with
        | zero =>
          simp only [pow_zero, one_mul, B.z_zero]
          exact (abs_of_pos B.v_zero_pos).symm
        | succ j => rw [B.v_at_z (j + 1) (by omega), abs_zero, mul_zero]
      · rcases eq_or_lt_of_le ht.2 with rfl | h2
        · rw [B.v_at_z (k + 1) (by omega), abs_zero, mul_zero]
        · have hs := B.v_sign k t ⟨h1, h2⟩
          by_cases he : Even k
          · rw [ite_eq_left he] at hs
            rw [he.neg_one_pow, one_mul, abs_of_pos hs]
          · rw [ite_eq_right he] at hs
            rw [Nat.not_even_iff_odd.mp he |>.neg_one_pow, abs_of_neg hs]; ring
  intro n hn
  rw [hInt_eq_sum n]
  -- Pair consecutive terms: `S(2k) = ∑_{j<k} (A(2j) - A(2j+1)) > 0`, `S(2k+1) = S(2k) + A(2k) > 0`
  have haux : ∀ k : ℕ, 0 ≤ ∑ m ∈ Finset.range (2 * k), (-1 : ℝ) ^ m * A m ∧
      (1 ≤ k → 0 < ∑ m ∈ Finset.range (2 * k), (-1 : ℝ) ^ m * A m) := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : (-1 : ℝ) ^ (2 * j) = 1 := (even_two_mul j).neg_one_pow
      have h2 : (-1 : ℝ) ^ (2 * j + 1) = -1 := (Odd.neg_one_pow ⟨j, rfl⟩)
      rw [h1, h2]
      have hdiff : 0 < A (2 * j) - A (2 * j + 1) := sub_pos.mpr (hA_dec (2 * j))
      exact ⟨by linarith [ih.1], fun _ => by linarith [ih.1]⟩
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by ring]
    exact (haux k).2 (by omega)
  · rw [Finset.sum_range_succ, (even_two_mul k).neg_one_pow, one_mul]
    linarith [(haux k).1, hA_pos (2 * k)]

/-! ### 3. Corollary 1(i) and Corollary 1(ii): Strip Scaling and Convex Patch Steiner Bound -/

/-- Corollary 1(i): Exact strip tail ratio `m_s = 1 / j_{1/6,1}` from positive spectral weights
`c_n > 0` and strictly increasing eigenvalues `0 < λ_0 < λ_1 < ⋯`, yielding the strip bound
`I(S₀)/I_CL(S₀) ≤ 1 + (2 / λ_0) (d / W)`. -/
theorem cor_1_strip_bound {d W : ℝ} (hd : 0 < d) (hW : 0 < W)
    (c lam : ℕ → ℝ)
    (hc_pos : ∀ n, 0 < c n)
    (hlam_pos : 0 < lam 0)
    (hlam_mono : StrictMono lam)
    (hsum_K : ∀ s > 0, Summable (fun n => c n * Real.exp (-(lam n * s))))
    (hsum_T : ∀ s > 0, Summable (fun n => (c n / lam n) * Real.exp (-(lam n * s)))) :
    let K1D : ℝ → ℝ := fun u => d ^ (-(1 : ℝ) / 3) * ∑' n, c n * Real.exp (-(lam n * (|u| / d)))
    let Tail : ℝ → ℝ := fun u => d ^ ((2 : ℝ) / 3) * ∑' n, (c n / lam n) * Real.exp (-(lam n * (u / d)))
    -- (1) Exact pointwise tail bound `Tail(u) ≤ (d / lam 0) * K1D(u)` for all `u > 0`
    (∀ u > 0, Tail u ≤ (d / lam 0) * K1D u) ∧
    -- (2) For the test measure `ρ_strip` of total mass `W + 2 * (d / lam 0)`,
    --     the strip mass ratio equals `1 + (2 / lam 0) * (d / W)` and covers `(-W/2, W/2)`!
    (∀ x ∈ Set.Ioo (-(W / 2)) (W / 2),
      (1 / 2 : ℝ) * d ^ ((2 : ℝ) / 3) ≤
        (1 / 2 : ℝ) * d ^ ((2 : ℝ) / 3) +
          ((d / lam 0) * K1D (W / 2 - x) - Tail (W / 2 - x)) +
          ((d / lam 0) * K1D (W / 2 + x) - Tail (W / 2 + x))) ∧
    (W + 2 * (d / lam 0)) / W = 1 + (2 / lam 0) * (d / W) := by
  intro K1D Tail
  have htail_le : ∀ u > 0, Tail u ≤ (d / lam 0) * K1D u := by
    intro u hu
    have hs : 0 < u / d := div_pos hu hd
    dsimp only [Tail, K1D]
    rw [abs_of_pos hu]
    have hd_pow : d * d ^ (-(1 : ℝ) / 3) = d ^ ((2 : ℝ) / 3) := by
      conv_lhs => lhs; rw [← Real.rpow_one d]
      rw [← Real.rpow_add hd]; congr 1; norm_num
    have hrhs : (d / lam 0) * (d ^ (-(1 : ℝ) / 3) * ∑' n, c n * Real.exp (-(lam n * (u / d)))) =
        d ^ ((2 : ℝ) / 3) * ∑' n, (c n / lam 0) * Real.exp (-(lam n * (u / d))) := by
      rw [show (d / lam 0) * (d ^ (-(1 : ℝ) / 3) * ∑' n, c n * Real.exp (-(lam n * (u / d)))) =
          (d * d ^ (-(1 : ℝ) / 3)) * ((lam 0)⁻¹ * ∑' n, c n * Real.exp (-(lam n * (u / d)))) by ring,
        hd_pow, ← tsum_mul_left]
      congr 1; apply tsum_congr; intro n; ring
    rw [hrhs]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hd.le _)
    have hsum_rhs : Summable (fun n => (c n / lam 0) * Real.exp (-(lam n * (u / d)))) := by
      have h1 := (hsum_K (u / d) hs).mul_left (lam 0)⁻¹
      exact h1.congr fun n => by ring
    exact (hsum_T (u / d) hs).tsum_le_tsum (fun n => by
      have hlam_ge : lam 0 ≤ lam n := hlam_mono.monotone (Nat.zero_le n)
      have hdiv : c n / lam n ≤ c n / lam 0 :=
        div_le_div_of_nonneg_left (hc_pos n).le hlam_pos hlam_ge
      exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le) hsum_rhs
  refine ⟨htail_le, ?_, ?_⟩
  · intro x hx
    have h1 := htail_le (W / 2 - x) (by linarith [hx.2])
    have h2 := htail_le (W / 2 + x) (by linarith [hx.1])
    linarith
  · field_simp [hW.ne', hlam_pos.ne']

/-- Corollary 1(ii): Bounded convex 3D patch Steiner parallel-body ceiling. -/
theorem cor_1_convex_patch_bound (C : ConvexPatchData) {d lam δ : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hδ_lt : δ < 1)
    (K : Point2 → ℝ)
    (hK_nonneg : ∀ y, 0 ≤ K y)
    (hK_int : Integrable K volume)
    (hK_ball : ∫ y in Metric.closedBall (0 : Point2) (lam * d), K y =
      (1 / 2 : ℝ) * d ^ ((2 : ℝ) / 3) * (1 - δ)) :
    let S_par : Set Point2 := {x : Point2 | ∃ y ∈ C.S₀, dist x y ≤ lam * d}
    let Mρ : ℝ := (1 - δ)⁻¹ * volume.real S_par
    -- (1) Exact Steiner mass ratio
    Mρ / C.A₀ = (1 + lam * (C.P₀ * d / C.A₀) + Real.pi * lam ^ 2 * (d ^ 2 / C.A₀)) / (1 - δ) ∧
    -- (2) Covering property `(K * ρ_λ)(x) ≥ (1/2) d^(2/3)` for every `x ∈ S₀`
    (∀ x ∈ C.S₀,
      (1 / 2 : ℝ) * d ^ ((2 : ℝ) / 3) ≤
        (1 - δ)⁻¹ * ∫ y in S_par, K (x - y)) := by
  intro S_par Mρ
  have h1m : 0 < 1 - δ := by linarith
  refine ⟨?_, ?_⟩
  · dsimp only [Mρ, S_par]
    rw [C.steiner_area (lam * d) (mul_pos hlam hd)]
    have hA_ne : C.A₀ ≠ 0 := C.hA₀.ne'
    have h1m_ne : 1 - δ ≠ 0 := h1m.ne'
    field_simp
  · intro x hx
    have hball_sub : Metric.closedBall x (lam * d) ⊆ S_par := fun y hy =>
      ⟨x, hx, by rwa [Metric.mem_closedBall] at hy⟩
    have hchange : ∫ y in Metric.closedBall x (lam * d), K (x - y) =
        ∫ z in Metric.closedBall (0 : Point2) (lam * d), K z := by
      -- Translation + reflection `y ↦ x - y` preserves Lebesgue measure on `Point2` and maps `closedBall x r` to `closedBall 0 r`
      have h1 : ∫ y in Metric.closedBall x (lam * d), K (x - y) =
          ∫ z in (fun y => x - y) '' Metric.closedBall x (lam * d), K z := by
        have hmp : MeasurePreserving (fun y : Point2 => x - y) volume volume :=
          Measure.measurePreserving_sub_left volume x
        rw [← hmp.setIntegral_image_emb (MeasurableEquiv.subLeft x).measurableEmbedding]
      have himg : (fun y : Point2 => x - y) '' Metric.closedBall x (lam * d) =
          Metric.closedBall (0 : Point2) (lam * d) := by
        ext z
        simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm, sub_zero]
        constructor
        · rintro ⟨y, hy, rfl⟩
          rwa [norm_sub_rev]
        · intro hz
          exact ⟨x - z, by simpa [sub_sub_cancel, norm_sub_rev] using hz, by abel⟩
      rwa [himg] at h1
    have hmono : ∫ y in Metric.closedBall x (lam * d), K (x - y) ≤ ∫ y in S_par, K (x - y) := by
      have hint_sub : IntegrableOn (fun y => K (x - y)) S_par volume :=
        ((Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable hK_int).integrableOn
      exact setIntegral_mono_set hint_sub (Eventually.of_forall fun y => hK_nonneg (x - y))
        (Eventually.of_forall hball_sub)
    rw [hchange, hK_ball] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr h1m.le)
    have hsimp : (1 - δ)⁻¹ * ((1 / 2 : ℝ) * d ^ ((2 : ℝ) / 3) * (1 - δ)) =
        (1 / 2 : ℝ) * d ^ ((2 : ℝ) / 3) := by
      field_simp [h1m.ne']
    linarith

end SpaceChargeLaw
