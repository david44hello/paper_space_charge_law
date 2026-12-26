-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpaceChargeLaw.Proofs.Planar
public import SpaceChargeLaw.Proofs.Relativistic

/-!
# Theorem 4: Exact 3D Relativistic Space-Charge Law with Self-Magnetic Fields
-/

@[expose] public section

namespace SpaceChargeLaw

open MeasureTheory Filter Topology

/-- Helper: curved 3D coarea lower bound on `∫_Ω wp p (h) * ‖J‖` in terms of `I * ∫_0^1 (wp p t / M t) dt`. -/
lemma curved_coarea_weight_ge (D : DiodeDomain) {ε₀ : ℝ} (H : VacuumPotential D ε₀)
    (C : CoareaSlicing D H)
    {J : Point3 → Point3} {I : ℝ}
    (hcontDiff_J : ContDiffOn ℝ 1 J D.Ω)
    (hcontOn_J : ContinuousOn J (closure D.Ω))
    (hdiv_J : ∀ x ∈ D.Ω, div3 J x = 0)
    (hJ_ΓN : ∀ x ∈ D.ΓN, inner ℝ (J x) (D.ν x) = 0)
    (hint_J_Γ₁ : IntegrableOn (fun x => inner ℝ (J x) (D.ν x)) D.Γ₁ D.σ₁)
    (hI_eq : I = ∫ x in D.Γ₁, inner ℝ (J x) (D.ν x) ∂D.σ₁)
    {g M : ℝ → ℝ}
    (hg_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g t)
    (hM_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < M t)
    (hM_bound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ᵐ x ∂(C.muSlice t), ‖grad3 H.h x‖ ≤ M t)
    (hInt_gJ : IntegrableOn (fun x => g (H.h x) * ‖J x‖) D.Ω volume)
    (hInt_gM : IntervalIntegrable (fun t => g t / M t) volume 0 1) :
    I * (∫ t in (0 : ℝ)..1, g t / M t) ≤ ∫ x in D.Ω, g (H.h x) * ‖J x‖ := by
  have hflux := lem_1_equipotential_flux_general D H C J I hcontDiff_J hcontOn_J hdiv_J hJ_ΓN
    hint_J_Γ₁ hI_eq
  let q : Point3 → ℝ := fun x => g (H.h x) * ‖J x‖ / ‖grad3 H.h x‖
  have hq_int : IntegrableOn (fun x => q x * ‖grad3 H.h x‖) D.Ω volume := by
    refine hInt_gJ.congr_fun_ae ?_
    filter_upwards [C.ae_grad_h_ne_zero] with x hx
    dsimp only [q]
    have hpos : ‖grad3 H.h x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    field_simp
  have hcoarea := C.coarea_eq q hq_int
  have hlhs : ∫ x in D.Ω, g (H.h x) * ‖J x‖ = ∫ t in (0 : ℝ)..1, ∫ x, q x ∂(C.muSlice t) := by
    rw [← hcoarea]
    refine setIntegral_congr_ae D.isOpen_Ω.measurableSet ?_
    have hne := (ae_restrict_iff' D.isOpen_Ω.measurableSet).mp C.ae_grad_h_ne_zero
    filter_upwards [hne] with x hx _
    dsimp only [q]
    have hpos : ‖grad3 H.h x‖ ≠ 0 := norm_ne_zero_iff.mpr (hx ‹_›)
    field_simp
  rw [hlhs, ← intervalIntegral.integral_const_mul]
  have hslice_int := (C.coarea_integrable_slice q hq_int).2
  have hslice_ae_int := (C.coarea_integrable_slice q hq_int).1
  have hInt_normJ_gradh : IntegrableOn (fun x => ‖J x‖ * ‖grad3 H.h x‖) D.Ω volume :=
    ((hcontOn_J.norm.mul H.contOn_grad_h.norm).integrableOn_compact D.isCompact_closure_Ω).mono_set
      subset_closure
  have hJ_slice_int := (C.coarea_integrable_slice (fun x => ‖J x‖) hInt_normJ_gradh).1
  have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by
    rw [ae_iff]
    have : {t : ℝ | ¬t ≠ 1} = {(1 : ℝ)} := by ext t; simp
    rw [this]; exact measure_singleton 1
  refine intervalIntegral.integral_mono_ae_restrict zero_le_one (hInt_gM.const_mul I) hslice_int ?_
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [hflux, hslice_ae_int, hJ_slice_int, C.ae_grad_h_ne_zero_slice,
    ae_restrict_mem measurableSet_Ioo] with t ht_flux ht_q ht_J ht_gn ht_oo
  have h1 : (g t / M t) * ∫ x, ‖J x‖ ∂(C.muSlice t) ≤ ∫ x, q x ∂(C.muSlice t) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (ht_J.const_mul _) ht_q ?_
    filter_upwards [C.supported_slice t ht_oo, hM_bound t ht_oo, ht_gn] with x hx hMb hgn
    dsimp only [q]
    rw [hx.2]
    have hgn_pos : 0 < ‖grad3 H.h x‖ := norm_pos_iff.mpr hgn
    have hdiv : 1 / M t ≤ 1 / ‖grad3 H.h x‖ := one_div_le_one_div_of_le hgn_pos hMb
    calc g t / M t * ‖J x‖ = g t * ‖J x‖ * (1 / M t) := by ring
      _ ≤ g t * ‖J x‖ * (1 / ‖grad3 H.h x‖) :=
          mul_le_mul_of_nonneg_left hdiv (mul_nonneg (hg_nonneg t ht_oo) (norm_nonneg _))
      _ = g t * ‖J x‖ / ‖grad3 H.h x‖ := by ring
  have hcoeff : 0 ≤ g t / M t := div_nonneg (hg_nonneg t ht_oo) (hM_pos t ht_oo).le
  calc I * (g t / M t) = (g t / M t) * I := by ring
    _ ≤ (g t / M t) * ∫ x, ‖J x‖ ∂(C.muSlice t) := mul_le_mul_of_nonneg_left ht_flux.2 hcoeff
    _ ≤ ∫ x, q x ∂(C.muSlice t) := h1

/-- Theorem 4(a) (`eq:thm4a`): Curved 3D relativistic space-charge ceiling for all `p ∈ [0, 1/2]`. -/
theorem thm_4a_relativistic_curved (D : DiodeDomain) (P : PhysicalParams) (c : ℝ)
    (H : VacuumPotential D P.ε₀) (C : CoareaSlicing D H) (F : RelKineticFlow D P c)
    (M : ℝ → ℝ)
    (hM_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < M t)
    (hM_bound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ᵐ x ∂(C.muSlice t), ‖grad3 H.h x‖ ≤ M t)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hInt_wpM : IntervalIntegrable (fun t => wp p t / M t) volume 0 1)
    (hden_pos : 0 < ∫ t in (0 : ℝ)..1, wp p t / M t) :
    let ψV : ℝ := P.e * P.V / (P.m * c ^ 2)
    F.I ≤ P.ε₀ * c * (P.m * c ^ 2 / P.e) * (H.Cvac / P.ε₀) *
      (relCp p ψV * ψV ^ (p + 1) / ((p + 1) * ∫ t in (0 : ℝ)..1, wp p t / M t)) := by
  intro ψV
  have hψV_pos : 0 < ψV := by have := P.he; have := P.hV; have := P.hm; have := F.hc; positivity
  have hpot := lem_1_rel_potential_bounds D P c H F
  have hJ_bd := lem_1_rel_J_bound D P c H F
  let k : ℝ := P.e / (P.m * c ^ 2)
  have hk_pos : 0 < k := by have := P.he; have := P.hm; have := F.hc; positivity
  let ψ : Point3 → ℝ := fun x => k * F.φ x
  have hψ_eq : ∀ x, ψ x = P.e * F.φ x / (P.m * c ^ 2) := fun x => by dsimp only [ψ, k]; ring
  have hψV_eq : ψV = k * P.V := by dsimp only [ψV, k]; ring
  have hlap_nonneg : ∀ x ∈ D.Ω, 0 ≤ laplacian3 F.φ x := fun x hx => by
    rw [F.gauss_law x hx, F.n_eq x hx]
    exact mul_nonneg (div_nonneg P.he.le P.hε₀.le) ENNReal.toReal_nonneg
  have hlap_ψ : ∀ x ∈ D.Ω, laplacian3 ψ x = k * laplacian3 F.φ x := fun x hx =>
    laplacian3_const_mul D.isOpen_Ω k F.contDiff_φ hx
  have hgrad_ψ : ∀ x ∈ D.Ω, grad3 ψ x = k • grad3 F.φ x := fun x hx =>
    grad3_const_mul k F.φ (differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) F.contDiff_φ hx)
  -- Apply Proposition 1(1) directly to `F.φ` (scaled by `k` to get `ψ`)!
  have ⟨_, hInt1, _, hmaster⟩ := prop_1_master_power_law D P.hε₀ P.hV H
    F.contOn_φ F.contDiff_φ F.contOn_grad_φ
    (fun x hx => (hpot x hx).1) hlap_nonneg F.φ_Γ₀ (fun x hx => (F.φ_Γ₁ x hx).le) F.φ_ΓN
    F.grad_φ_Γ₀_nonpos F.int_grad_φ_Γ₀ F.int_lap_φ F.int_grad_sq_φ hp0 (by linarith)
  have hgrad_def_nonneg :
      0 ≤ (4 * p / (p + 1)) * (∫ x in D.Ω, wp p (H.h x) * (H.h x) ^ 2 *
        ‖grad3 (fun y => (F.φ y) ^ ((p + 1) / 2) / H.h y) x‖ ^ 2) := by
    refine mul_nonneg (by positivity) (setIntegral_nonneg D.isOpen_Ω.measurableSet fun x hx => ?_)
    have := wp_nonneg hp0 (by linarith) (H.h_pos x hx) (H.h_lt_one x hx).le
    positivity
  have hmaster1 : (p + 1) * (∫ x in D.Ω, wp p (H.h x) * (F.φ x) ^ p * laplacian3 F.φ x) ≤
      P.V ^ (p + 1) * (H.Cvac / P.ε₀) := by linarith
  -- Pointwise bound: `‖J x‖ ≤ ε₀ c (m c² / e) * c_p(ψV) * k^(p+1) * φ^p Δφ`
  have hJ_pw : ∀ x ∈ D.Ω,
      ‖F.J x‖ ≤ (P.ε₀ * c * (P.m * c ^ 2 / P.e) * relCp p ψV * k ^ (p + 1)) *
        ((F.φ x) ^ p * laplacian3 F.φ x) := by
    intro x hx
    have hψ_nonneg : 0 ≤ ψ x := mul_nonneg hk_pos.le (hpot x (subset_closure hx)).1
    have hψ_le : ψ x ≤ ψV := by
      have h1 := (hpot x (subset_closure hx)).2
      have h2 : F.φ x ≤ P.V := le_trans h1 (mul_le_of_le_one_right P.hV.le (H.h_lt_one x hx).le)
      rw [hψV_eq]; exact mul_le_mul_of_nonneg_left h2 hk_pos.le
    have hF_le := relF_le_relCp_mul_rpow hp0 hp1 hψV_pos (ψ x) ⟨hψ_nonneg, hψ_le⟩
    have hjb := hJ_bd x hx
    have hfun_eq : (fun y => P.e * F.φ y / (P.m * c ^ 2)) = ψ := funext fun y => (hψ_eq y).symm
    rw [hfun_eq, hlap_ψ x hx, ← hψ_eq x] at hjb
    have hψ_pow : (ψ x) ^ p = k ^ p * (F.φ x) ^ p :=
      Real.mul_rpow hk_pos.le (hpot x (subset_closure hx)).1
    have hk_pow : k ^ p * k = k ^ (p + 1) := by
      rw [Real.rpow_add hk_pos, Real.rpow_one]
    have hcoef : 0 ≤ P.ε₀ * c * (P.m * c ^ 2 / P.e) := by
      have := P.hε₀; have := F.hc; have := P.hm; have := P.he; positivity
    calc ‖F.J x‖
        ≤ P.ε₀ * c * (P.m * c ^ 2 / P.e) * relF (ψ x) * (k * laplacian3 F.φ x) := hjb
      _ ≤ P.ε₀ * c * (P.m * c ^ 2 / P.e) * (relCp p ψV * (ψ x) ^ p) * (k * laplacian3 F.φ x) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hF_le hcoef) (mul_nonneg hk_pos.le (hlap_nonneg x hx))
      _ = P.ε₀ * c * (P.m * c ^ 2 / P.e) * relCp p ψV * (k ^ p * k) * ((F.φ x) ^ p * laplacian3 F.φ x) := by
          rw [hψ_pow]; ring
      _ = (P.ε₀ * c * (P.m * c ^ 2 / P.e) * relCp p ψV * k ^ (p + 1)) *
          ((F.φ x) ^ p * laplacian3 F.φ x) := by rw [hk_pow]
  set Krel : ℝ := P.ε₀ * c * (P.m * c ^ 2 / P.e) * relCp p ψV * k ^ (p + 1)
  have hKrel_nonneg : 0 ≤ Krel := by
    have := P.hε₀; have := F.hc; have := P.hm; have := P.he
    have := relCp_nonneg hp0 hp1 hψV_pos; positivity
  have hInt_wpJ : IntegrableOn (fun x => wp p (H.h x) * ‖F.J x‖) D.Ω volume := by
    have hcont_wp : ContinuousOn (wp p) (Set.Ioi (0 : ℝ)) := by
      unfold wp
      split_ifs
      · exact Real.continuousOn_log.neg.mono (fun t ht => (Set.mem_Ioi.mp ht).ne')
      · exact (((continuousOn_id.rpow_const fun t ht => Or.inl (Set.mem_Ioi.mp ht).ne').sub
          continuousOn_const).div_const _)
    have hmeas : AEStronglyMeasurable (fun x => wp p (H.h x) * ‖F.J x‖) (volume.restrict D.Ω) :=
      ((hcont_wp.comp (H.contOn_h.mono subset_closure) (fun x hx => H.h_pos x hx)).mul
        (F.contOn_J.mono subset_closure).norm).aestronglyMeasurable D.isOpen_Ω.measurableSet
    refine (hInt1.const_mul Krel).mono' hmeas ?_
    filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet] with x hx
    have hw0 := wp_nonneg hp0 (by linarith) (H.h_pos x hx) (H.h_lt_one x hx).le
    rw [Real.norm_of_nonneg (mul_nonneg hw0 (norm_nonneg _))]
    calc wp p (H.h x) * ‖F.J x‖
        ≤ wp p (H.h x) * (Krel * ((F.φ x) ^ p * laplacian3 F.φ x)) :=
          mul_le_mul_of_nonneg_left (hJ_pw x hx) hw0
      _ = Krel * (wp p (H.h x) * (F.φ x) ^ p * laplacian3 F.φ x) := by ring
  have hslice := curved_coarea_weight_ge D H C F.contDiff_J F.contOn_J F.div_J F.J_ΓN
    F.int_J_Γ₁ F.I_eq (fun t ht => wp_nonneg hp0 (by linarith) ht.1 ht.2.le)
    hM_pos hM_bound hInt_wpJ hInt_wpM
  have hint_le : ∫ x in D.Ω, wp p (H.h x) * ‖F.J x‖ ≤
      Krel * ∫ x in D.Ω, wp p (H.h x) * (F.φ x) ^ p * laplacian3 F.φ x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hInt_wpJ (hInt1.const_mul Krel) D.isOpen_Ω.measurableSet fun x hx => ?_
    have hw0 := wp_nonneg hp0 (by linarith) (H.h_pos x hx) (H.h_lt_one x hx).le
    calc wp p (H.h x) * ‖F.J x‖
        ≤ wp p (H.h x) * (Krel * ((F.φ x) ^ p * laplacian3 F.φ x)) :=
          mul_le_mul_of_nonneg_left (hJ_pw x hx) hw0
      _ = Krel * (wp p (H.h x) * (F.φ x) ^ p * laplacian3 F.φ x) := by ring
  have hchain : (p + 1) * (F.I * ∫ t in (0 : ℝ)..1, wp p t / M t) ≤
      Krel * (P.V ^ (p + 1) * (H.Cvac / P.ε₀)) := by
    calc (p + 1) * (F.I * ∫ t in (0 : ℝ)..1, wp p t / M t)
        ≤ (p + 1) * (Krel * ∫ x in D.Ω, wp p (H.h x) * (F.φ x) ^ p * laplacian3 F.φ x) :=
          mul_le_mul_of_nonneg_left (le_trans hslice hint_le) (by linarith)
      _ = Krel * ((p + 1) * ∫ x in D.Ω, wp p (H.h x) * (F.φ x) ^ p * laplacian3 F.φ x) := by ring
      _ ≤ Krel * (P.V ^ (p + 1) * (H.Cvac / P.ε₀)) :=
          mul_le_mul_of_nonneg_left hmaster1 hKrel_nonneg
  have hpow_combine : k ^ (p + 1) * P.V ^ (p + 1) = ψV ^ (p + 1) := by
    rw [hψV_eq, Real.mul_rpow hk_pos.le P.hV.le]
  have hrhs_eq : Krel * (P.V ^ (p + 1) * (H.Cvac / P.ε₀)) =
      P.ε₀ * c * (P.m * c ^ 2 / P.e) * (H.Cvac / P.ε₀) * (relCp p ψV * ψV ^ (p + 1)) := by
    dsimp only [Krel]
    calc P.ε₀ * c * (P.m * c ^ 2 / P.e) * relCp p ψV * k ^ (p + 1) * (P.V ^ (p + 1) * (H.Cvac / P.ε₀))
        = P.ε₀ * c * (P.m * c ^ 2 / P.e) * (H.Cvac / P.ε₀) * (relCp p ψV * (k ^ (p + 1) * P.V ^ (p + 1))) := by ring
      _ = P.ε₀ * c * (P.m * c ^ 2 / P.e) * (H.Cvac / P.ε₀) * (relCp p ψV * ψV ^ (p + 1)) := by
          rw [hpow_combine]
  rw [hrhs_eq] at hchain
  have hden_tot : 0 < (p + 1) * ∫ t in (0 : ℝ)..1, wp p t / M t := mul_pos (by linarith) hden_pos
  have hdiv : F.I ≤ P.ε₀ * c * (P.m * c ^ 2 / P.e) * (H.Cvac / P.ε₀) * (relCp p ψV * ψV ^ (p + 1)) /
      ((p + 1) * ∫ t in (0 : ℝ)..1, wp p t / M t) :=
    (le_div_iff₀ hden_tot).mpr (by linarith)
  calc F.I ≤ P.ε₀ * c * (P.m * c ^ 2 / P.e) * (H.Cvac / P.ε₀) * (relCp p ψV * ψV ^ (p + 1)) /
          ((p + 1) * ∫ t in (0 : ℝ)..1, wp p t / M t) := hdiv
    _ = P.ε₀ * c * (P.m * c ^ 2 / P.e) * (H.Cvac / P.ε₀) *
        (relCp p ψV * ψV ^ (p + 1) / ((p + 1) * ∫ t in (0 : ℝ)..1, wp p t / M t)) := by ring

/-- Theorem 4(b) (`eq:thm4b`): Planar and periodic 3D relativistic space-charge ceiling for all
`p ∈ [0, 1/2]`, recovering exact non-relativistic `I_CL` at `p = 1/2` and exact ultra-relativistic
Jory–Trivelpiece ceiling `2 ε₀ c F(ψ_V) V A / d² < 2 ε₀ c V A / d²` at `p = 0`. -/
theorem thm_4b_relativistic_planar (D : DiodeDomain) (P : PhysicalParams) (c : ℝ)
    (H : VacuumPotential D P.ε₀) (G : PlanarGeometry D H) (C : CoareaSlicing D H)
    (F : RelKineticFlow D P c) :
    let ψV : ℝ := P.e * P.V / (P.m * c ^ 2)
    (∀ p ∈ Set.Icc (0 : ℝ) (1 / 2),
      F.I ≤ P.ε₀ * c * (P.m * c ^ 2 / P.e) * (G.A / G.d ^ 2) *
        (2 * (1 - p) / (p + 1) ^ 2 * relCp p ψV * ψV ^ (p + 1))) ∧
    F.I ≤ I_CL P.ε₀ P.e P.m P.V G.d G.A ∧
    F.I ≤ 2 * P.ε₀ * c * relF ψV * P.V * G.A / G.d ^ 2 ∧
    F.I < 2 * P.ε₀ * c * P.V * G.A / G.d ^ 2 := by
  intro ψV
  have hψV_pos : 0 < ψV := by have := P.he; have := P.hV; have := P.hm; have := F.hc; positivity
  have hmain : ∀ p ∈ Set.Icc (0 : ℝ) (1 / 2),
      F.I ≤ P.ε₀ * c * (P.m * c ^ 2 / P.e) * (G.A / G.d ^ 2) *
        (2 * (1 - p) / (p + 1) ^ 2 * relCp p ψV * ψV ^ (p + 1)) := by
    intro p ⟨hp0, hp1⟩
    let M : ℝ → ℝ := fun _ => 1 / G.d
    have hM_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < M t := fun _ _ => by have := G.hd; positivity
    have hM_bd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ᵐ x ∂(C.muSlice t), ‖grad3 H.h x‖ ≤ M t := by
      intro t ht
      filter_upwards [C.supported_slice t ht] with x hx
      -- `‖grad3 H.h x‖ = 1 / G.d` on `D.Ω`
      have heq : H.h =ᶠ[𝓝 x] fun y : Point3 => (1 / G.d) * y 2 := by
        filter_upwards [D.isOpen_Ω.mem_nhds hx.1] with y hy
        rw [G.h_eq_z y (subset_closure hy)]; ring
      have hproj : HasFDerivAt (fun y : Point3 => y 2)
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
      have hfd : fderiv ℝ H.h x = (1 / G.d) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) := by
        rw [heq.fderiv_eq, (hproj.const_mul (1 / G.d)).fderiv]
      have hgrad : grad3 H.h x = (1 / G.d) • e3 2 := by
        ext i
        rw [grad3_apply, partial3, hfd]
        fin_cases i <;> simp [e3, EuclideanSpace.proj]
      rw [hgrad, norm_smul, Real.norm_of_nonneg (by have := G.hd; positivity), norm_e3, mul_one]
    have hint_wp := intervalIntegrable_wp hp0 (by linarith)
    have hint_wpM : IntervalIntegrable (fun t => wp p t / M t) volume 0 1 := by
      have hfun : (fun t => wp p t / M t) = fun t => G.d * wp p t := by
        ext t; dsimp only [M]; field_simp
      rw [hfun]; exact hint_wp.const_mul G.d
    have hden_eq : ∫ t in (0 : ℝ)..1, wp p t / M t = G.d * ((p + 1) / (2 * (1 - p))) := by
      have hfun : (fun t => wp p t / M t) = fun t => G.d * wp p t := by
        ext t; dsimp only [M]; field_simp
      rw [hfun, intervalIntegral.integral_const_mul, integral_wp_eq hp0 (by linarith)]
    have hden_pos : 0 < ∫ t in (0 : ℝ)..1, wp p t / M t := by
      rw [hden_eq]
      have hd' := G.hd
      have hp1' : 0 < p + 1 := by linarith
      have h1mp' : 0 < 1 - p := by linarith
      positivity
    have h4a := thm_4a_relativistic_curved D P c H C F M hM_pos hM_bd hp0 hp1 hint_wpM hden_pos
    rw [hden_eq, G.Cvac_planar] at h4a
    have hε₀_ne : P.ε₀ ≠ 0 := P.hε₀.ne'
    have hd_ne : G.d ≠ 0 := G.hd.ne'
    have hp1_ne : p + 1 ≠ 0 := by linarith
    have h1mp_ne : 1 - p ≠ 0 := by linarith
    refine le_trans h4a (le_of_eq ?_)
    dsimp only [ψV]
    field_simp
  refine ⟨hmain, ?_, ?_, ?_⟩
  · -- At `p = 1/2`, exact recovery of `I_CL`
    have hhalf := hmain (1 / 2) ⟨by norm_num, le_rfl⟩
    have hcp : relCp (1 / 2) ψV = Real.sqrt 2 := by
      unfold relCp; rw [ite_eq_right (by norm_num : (1 / 2 : ℝ) ≠ 0), ite_eq_left rfl]
    rw [hcp] at hhalf
    refine le_trans hhalf (le_of_eq ?_)
    unfold I_CL J_CL
    have h32 : (1 / 2 : ℝ) + 1 = (3 : ℝ) / 2 := by norm_num
    rw [h32]
    have hψ_rpow : ψV ^ ((3 : ℝ) / 2) = (P.e / (P.m * c ^ 2)) ^ ((3 : ℝ) / 2) * P.V ^ ((3 : ℝ) / 2) := by
      have h1 : ψV = (P.e / (P.m * c ^ 2)) * P.V := by dsimp only [ψV]; ring
      rw [h1, Real.mul_rpow (by have := P.he; have := P.hm; have := F.hc; positivity) P.hV.le]
    rw [hψ_rpow]
    have hcoeff : c * (P.m * c ^ 2 / P.e) * Real.sqrt 2 * (P.e / (P.m * c ^ 2)) ^ ((3 : ℝ) / 2) =
        Real.sqrt (2 * P.e / P.m) := by
      have hpos_k : 0 < P.e / (P.m * c ^ 2) := by have := P.he; have := P.hm; have := F.hc; positivity
      have hpow : (P.e / (P.m * c ^ 2)) ^ ((3 : ℝ) / 2) =
          (P.e / (P.m * c ^ 2)) * Real.sqrt (P.e / (P.m * c ^ 2)) := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hpos_k,
          Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [hpow]
      have hcancel : (P.m * c ^ 2 / P.e) * (P.e / (P.m * c ^ 2)) = 1 := by
        have := P.hm.ne'; have := F.hc.ne'; have := P.he.ne'; field_simp
      have hsqrt_c : c * Real.sqrt (P.e / (P.m * c ^ 2)) = Real.sqrt (P.e / P.m) := by
        rw [Real.sqrt_div P.he.le, Real.sqrt_mul P.hm.le, Real.sqrt_sq F.hc.le,
          Real.sqrt_div P.he.le]
        have := F.hc.ne'; field_simp
      calc c * (P.m * c ^ 2 / P.e) * Real.sqrt 2 *
            ((P.e / (P.m * c ^ 2)) * Real.sqrt (P.e / (P.m * c ^ 2)))
          = Real.sqrt 2 * ((P.m * c ^ 2 / P.e) * (P.e / (P.m * c ^ 2))) *
            (c * Real.sqrt (P.e / (P.m * c ^ 2))) := by ring
        _ = Real.sqrt 2 * 1 * Real.sqrt (P.e / P.m) := by rw [hcancel, hsqrt_c]
        _ = Real.sqrt (2 * (P.e / P.m)) := by rw [mul_one, ← Real.sqrt_mul zero_le_two]
        _ = Real.sqrt (2 * P.e / P.m) := by congr 1; ring
    calc P.ε₀ * c * (P.m * c ^ 2 / P.e) * (G.A / G.d ^ 2) *
          (2 * (1 - 1 / 2) / (3 / 2) ^ 2 * Real.sqrt 2 *
            ((P.e / (P.m * c ^ 2)) ^ ((3 : ℝ) / 2) * P.V ^ ((3 : ℝ) / 2)))
        = (4 / 9 : ℝ) * P.ε₀ *
          (c * (P.m * c ^ 2 / P.e) * Real.sqrt 2 * (P.e / (P.m * c ^ 2)) ^ ((3 : ℝ) / 2)) *
          (P.V ^ ((3 : ℝ) / 2) / G.d ^ 2) * G.A := by ring
      _ = (4 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) * (P.V ^ ((3 : ℝ) / 2) / G.d ^ 2) * G.A := by
          rw [hcoeff]
  · -- At `p = 0`, exact ultra-relativistic Jory–Trivelpiece ceiling `2 ε₀ c F(ψ_V) V A / d²`
    have h0 := hmain 0 ⟨le_rfl, by norm_num⟩
    have hcp : relCp 0 ψV = relF ψV := by unfold relCp; simp
    rw [hcp, zero_add, Real.rpow_one] at h0
    refine le_trans h0 (le_of_eq ?_)
    dsimp only [ψV]
    have he_ne : P.e ≠ 0 := P.he.ne'
    have hm_ne : P.m ≠ 0 := P.hm.ne'
    have hc_ne : c ≠ 0 := F.hc.ne'
    field_simp; ring
  · -- Strict inequality `< 2 ε₀ c V A / d²` since `F(ψ_V) < 1`
    have h0 := hmain 0 ⟨le_rfl, by norm_num⟩
    have hcp : relCp 0 ψV = relF ψV := by unfold relCp; simp
    rw [hcp, zero_add, Real.rpow_one] at h0
    have hle : F.I ≤ 2 * P.ε₀ * c * relF ψV * P.V * G.A / G.d ^ 2 := by
      refine le_trans h0 (le_of_eq ?_)
      dsimp only [ψV]
      have := P.he.ne'; have := P.hm.ne'; have := F.hc.ne'; field_simp; ring
    have hlt_F : relF ψV < 1 := relF_lt_one hψV_pos.le
    have hpos_factor : 0 < 2 * P.ε₀ * c * P.V * G.A / G.d ^ 2 := by
      have := P.hε₀; have := F.hc; have := P.hV; have := G.hA; have := G.hd; positivity
    calc F.I ≤ 2 * P.ε₀ * c * relF ψV * P.V * G.A / G.d ^ 2 := hle
      _ = relF ψV * (2 * P.ε₀ * c * P.V * G.A / G.d ^ 2) := by ring
      _ < 1 * (2 * P.ε₀ * c * P.V * G.A / G.d ^ 2) := mul_lt_mul_of_pos_right hlt_F hpos_factor
      _ = 2 * P.ε₀ * c * P.V * G.A / G.d ^ 2 := one_mul _

end SpaceChargeLaw
