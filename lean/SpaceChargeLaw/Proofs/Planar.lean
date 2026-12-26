-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpaceChargeLaw.Proofs.MasterIdentity

/-!
# Theorem 1: Exact 3D Planar and Periodic-Patch Child–Langmuir Law and Rigidity
-/

@[expose] public section

namespace SpaceChargeLaw

open MeasureTheory Filter Topology BigOperators

lemma norm_e3 (i : Fin 3) : ‖e3 i‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  fin_cases i <;> simp [e3]

lemma grad3_planar_h (D : DiodeDomain) {ε₀ : ℝ} (H : VacuumPotential D ε₀)
    (G : PlanarGeometry D H) {x : Point3} (hx : x ∈ D.Ω) :
    grad3 H.h x = (1 / G.d) • e3 2 ∧ ‖grad3 H.h x‖ = 1 / G.d := by
  have heq : H.h =ᶠ[𝓝 x] fun y : Point3 => (1 / G.d) * y 2 := by
    filter_upwards [D.isOpen_Ω.mem_nhds hx] with y hy
    rw [G.h_eq_z y (subset_closure hy)]
    ring
  have hproj : HasFDerivAt (fun y : Point3 => y 2) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have hfd : fderiv ℝ H.h x = (1 / G.d) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) := by
    rw [heq.fderiv_eq, (hproj.const_mul (1 / G.d)).fderiv]
  have hgrad : grad3 H.h x = (1 / G.d) • e3 2 := by
    ext i
    rw [grad3_apply, partial3, hfd]
    fin_cases i <;> simp [e3, EuclideanSpace.proj]
  refine ⟨hgrad, ?_⟩
  rw [hgrad, norm_smul, Real.norm_of_nonneg (by have := G.hd; positivity), norm_e3, mul_one]

/-- Helper: planar coarea slicing for any nonnegative weight `g(h(x))` on `D.Ω`. -/
lemma planar_coarea_weight_ge (D : DiodeDomain) {ε₀ : ℝ} (H : VacuumPotential D ε₀)
    (G : PlanarGeometry D H) (C : CoareaSlicing D H)
    {J : Point3 → Point3} {I : ℝ}
    (hcontDiff_J : ContDiffOn ℝ 1 J D.Ω)
    (hcontOn_J : ContinuousOn J (closure D.Ω))
    (hdiv_J : ∀ x ∈ D.Ω, div3 J x = 0)
    (hJ_ΓN : ∀ x ∈ D.ΓN, inner ℝ (J x) (D.ν x) = 0)
    (hint_J_Γ₁ : IntegrableOn (fun x => inner ℝ (J x) (D.ν x)) D.Γ₁ D.σ₁)
    (hI_eq : I = ∫ x in D.Γ₁, inner ℝ (J x) (D.ν x) ∂D.σ₁)
    {g : ℝ → ℝ} (hg_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g t)
    (hg_int : IntervalIntegrable g volume 0 1)
    (hInt_gJ : IntegrableOn (fun x => g (H.h x) * ‖J x‖) D.Ω volume) :
    I * G.d * (∫ t in (0 : ℝ)..1, g t) ≤ ∫ x in D.Ω, g (H.h x) * ‖J x‖ := by
  have hflux := lem_1_equipotential_flux_general D H C J I hcontDiff_J hcontOn_J hdiv_J hJ_ΓN
    hint_J_Γ₁ hI_eq
  have hd_pos : 0 < G.d := G.hd
  have hcoarea_int : IntegrableOn (fun x => (G.d * g (H.h x) * ‖J x‖) * ‖grad3 H.h x‖) D.Ω volume := by
    refine hInt_gJ.congr_fun (fun x hx => ?_) D.isOpen_Ω.measurableSet
    rw [(grad3_planar_h D H G hx).2]
    have hd_ne : G.d ≠ 0 := hd_pos.ne'
    field_simp
  have hcoarea := C.coarea_eq (fun x => G.d * g (H.h x) * ‖J x‖) hcoarea_int
  have hlhs_eq : ∫ x in D.Ω, g (H.h x) * ‖J x‖ =
      ∫ t in (0 : ℝ)..1, ∫ x, G.d * g (H.h x) * ‖J x‖ ∂(C.muSlice t) := by
    rw [← hcoarea]
    refine setIntegral_congr_fun D.isOpen_Ω.measurableSet fun x hx => ?_
    rw [(grad3_planar_h D H G hx).2]
    have hd_ne : G.d ≠ 0 := hd_pos.ne'
    field_simp
  rw [hlhs_eq]
  have hslice_int := (C.coarea_integrable_slice (fun x => G.d * g (H.h x) * ‖J x‖) hcoarea_int).2
  have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by
    rw [ae_iff]
    have : {t : ℝ | ¬t ≠ 1} = {(1 : ℝ)} := by ext t; simp
    rw [this]; exact measure_singleton 1
  have hmono : ∫ t in (0 : ℝ)..1, (I * G.d) * g t ≤
      ∫ t in (0 : ℝ)..1, ∫ x, G.d * g (H.h x) * ‖J x‖ ∂(C.muSlice t) := by
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one (hg_int.const_mul _) hslice_int ?_
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [hflux, ae_restrict_mem measurableSet_Ioo] with t ht ht_oo
    have hslice_eq : ∫ x, G.d * g (H.h x) * ‖J x‖ ∂(C.muSlice t) =
        (G.d * g t) * ∫ x, ‖J x‖ ∂(C.muSlice t) := by
      have hc : ∫ x, G.d * g (H.h x) * ‖J x‖ ∂(C.muSlice t) =
          ∫ x, (G.d * g t) * ‖J x‖ ∂(C.muSlice t) := by
        refine integral_congr_ae ?_
        filter_upwards [C.supported_slice t ht_oo] with x hx
        rw [hx.2]
      rw [hc, integral_const_mul]
    rw [hslice_eq]
    have hcoeff : 0 ≤ G.d * g t := mul_nonneg hd_pos.le (hg_nonneg t ht_oo)
    calc (I * G.d) * g t = (G.d * g t) * I := by ring
      _ ≤ (G.d * g t) * ∫ x, ‖J x‖ ∂(C.muSlice t) := mul_le_mul_of_nonneg_left ht.2 hcoeff
  rw [intervalIntegral.integral_const_mul] at hmono
  exact hmono

private lemma planar_rigidity_phi_exact (D : DiodeDomain) (P : PhysicalParams)
    (H : VacuumPotential D P.ε₀) (G : PlanarGeometry D H) (F : ColdKineticFlow D P)
    (hpot : ∀ x ∈ closure D.Ω, 0 ≤ F.φ x ∧ F.φ x ≤ P.V * H.h x)
    (hInt2 : IntegrableOn (fun x => ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (H.h x) ^ 2 *
      ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / H.h y) x‖ ^ 2) D.Ω volume)
    (hdef_zero : ∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (H.h x) ^ 2 *
      ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / H.h y) x‖ ^ 2 = 0)
    {x₁ : Point3} (hx₁ : x₁ ∈ D.Γ₁) :
    ∀ x ∈ D.Ω, F.φ x = P.V * (x 2 / G.d) ^ ((4 : ℝ) / 3) := by
  have hae_grad0 : ∀ᵐ x ∂(volume.restrict D.Ω),
      grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / H.h y) x = 0 := by
    have h0 := (integral_eq_zero_iff_of_nonneg_ae
      (by
        filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet] with x hx
        have h1 : (1 : ℝ) ≤ (H.h x) ^ (-(1 : ℝ) / 3) := by
          rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg (H.h_pos x hx).le]
          exact (one_le_inv₀ (Real.rpow_pos_of_pos (H.h_pos x hx) _)).mpr
            (Real.rpow_le_one (H.h_pos x hx).le (H.h_lt_one x hx).le (by norm_num))
        have hw0 : 0 ≤ (H.h x) ^ (-(1 : ℝ) / 3) - 1 := by linarith
        positivity)
      hInt2).mp hdef_zero
    filter_upwards [h0, ae_restrict_mem D.isOpen_Ω.measurableSet] with x hx hmem
    have hstrict : 0 < ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (H.h x) ^ 2 := by
      have h1 : (1 : ℝ) < (H.h x) ^ (-(1 : ℝ) / 3) := by
        rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg (H.h_pos x hmem).le]
        exact (one_lt_inv₀ (Real.rpow_pos_of_pos (H.h_pos x hmem) _)).mpr
          (Real.rpow_lt_one (H.h_pos x hmem).le (H.h_lt_one x hmem) (by norm_num))
      have hw : 0 < (H.h x) ^ (-(1 : ℝ) / 3) - 1 := by linarith
      have hh : 0 < H.h x := H.h_pos x hmem
      positivity
    have hsq0 : ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / H.h y) x‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hx).resolve_left hstrict.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  -- On the open set `U = {x ∈ D.Ω | 0 < F.φ x}`, `grad3 (φ^(3/4)/h)` is continuous, so `= 0` everywhere on `U`!
  let q : Point3 → ℝ := fun y => (F.φ y) ^ ((3 : ℝ) / 4) / H.h y
  let U : Set Point3 := {x ∈ D.Ω | 0 < F.φ x}
  have hU_isOpen : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxΩ, hxpos⟩
    have hcont : ContinuousAt F.φ x :=
      (F.contOn_φ.mono subset_closure).continuousAt (D.isOpen_Ω.mem_nhds hxΩ)
    filter_upwards [D.isOpen_Ω.mem_nhds hxΩ, hcont.preimage_mem_nhds (Ioi_mem_nhds hxpos)]
      with y hyΩ hypos
    exact ⟨hyΩ, hypos⟩
  have hq_grad_zero_U : ∀ x ∈ U, fderiv ℝ q x = 0 := by
    have hq_cd : ContDiffOn ℝ 1 q U := by
      have h1 : ContDiffOn ℝ 1 (fun y => (F.φ y) ^ ((3 : ℝ) / 4)) U :=
        ((F.contDiff_φ.mono (fun (_ : Point3) (h : _ ∈ U) => h.1)).of_le (by norm_num)).rpow_const_of_ne
          (fun y hy => hy.2.ne')
      exact h1.div ((H.contDiff_h.mono (fun (_ : Point3) (h : _ ∈ U) => h.1)).of_le (by norm_num))
        (fun y hy => (H.h_pos y hy.1).ne')
    have hcont_g : ContinuousOn (grad3 q) U := by
      have h1 : ContinuousOn (fderiv ℝ q) U :=
        (hq_cd.continuousOn_fderivWithin hU_isOpen.uniqueDiffOn (by decide)).congr
          fun y hy => (fderivWithin_of_isOpen hU_isOpen hy).symm
      have hpi : ContinuousOn (fun x (i : Fin 3) => partial3 i q x) U :=
        continuousOn_pi.mpr fun i =>
          (ContinuousLinearMap.apply ℝ ℝ (e3 i)).continuous.comp_continuousOn h1
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn hpi
    have hgrad_zero_U : ∀ x ∈ U, grad3 q x = 0 := by
      intro x hx
      by_contra hne
      have hopen_ne : IsOpen {y ∈ U | grad3 q y ≠ 0} := by
        rw [isOpen_iff_mem_nhds]
        intro y ⟨hyU, hyne⟩
        have hc : ContinuousAt (grad3 q) y := hcont_g.continuousAt (hU_isOpen.mem_nhds hyU)
        filter_upwards [hU_isOpen.mem_nhds hyU,
          hc.preimage_mem_nhds (isOpen_ne.mem_nhds hyne)] with z hzU hzne
        exact ⟨hzU, hzne⟩
      have hpos_meas : 0 < volume {y ∈ U | grad3 q y ≠ 0} :=
        hopen_ne.measure_pos volume ⟨x, hx, hne⟩
      have hzero_meas : volume {y ∈ U | grad3 q y ≠ 0} = 0 := by
        have hsub : {y ∈ U | grad3 q y ≠ 0} ⊆ {y ∈ D.Ω | grad3 q y ≠ 0} :=
          fun y hy => ⟨hy.1.1, hy.2⟩
        have h1 : volume.restrict D.Ω {y | grad3 q y ≠ 0} = 0 := ae_iff.mp hae_grad0
        have h2 : volume {y ∈ D.Ω | grad3 q y ≠ 0} = 0 := by
          have h3 : {y | grad3 q y ≠ 0} ∩ D.Ω = {y ∈ D.Ω | grad3 q y ≠ 0} := by ext y; simp [and_comm]
          rw [← h3, ← Measure.restrict_apply' D.isOpen_Ω.measurableSet]
          exact h1
        exact measure_mono_null hsub h2
      exact hpos_meas.ne' hzero_meas
    intro x hx
    have hdiff : DifferentiableAt ℝ q x :=
      differentiableAt_of_contDiffOn hU_isOpen (by decide) hq_cd hx
    ext v
    have hv : v = ∑ i : Fin 3, v i • e3 i := by
      ext j
      rw [Fin.sum_univ_three]
      fin_cases j <;> simp [e3]
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [ContinuousLinearMap.map_smul]
    change ∑ i : Fin 3, v i • fderiv ℝ q x (e3 i) = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : partial3 i q x = 0 := by
      have := congrArg (fun w : Point3 => w i) (hgrad_zero_U x hx)
      simpa [grad3_apply] using this
    simp [partial3] at hi
    rw [hi, smul_zero]
  -- Wait: use `x₁ ∈ D.Γ₁ ⊆ closure D.Ω` where `φ x₁ = V > 0` and `h x₁ = 1`, so `q → V^(3/4)` near `x₁`!
  -- Hence on `D.Ω`, the open set `S_c = {x ∈ D.Ω | q x = V^(3/4)}` is nonempty and clopen in `D.Ω`!
  set c₀ : ℝ := P.V ^ ((3 : ℝ) / 4) with hc₀_def
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos P.hV _
  -- First show `q` is locally constant on `U`
  have hq_loc_const : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, q y = q x := by
    intro x hx
    rcases Metric.isOpen_iff.mp hU_isOpen x hx with ⟨r, hr, hball⟩
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    exact (convex_ball x r).is_const_of_fderivWithin_eq_zero
      (fun z hz => by
        have hdiff : DifferentiableAt ℝ q z := by
          have hzU := hball hz
          have h1 : ContDiffOn ℝ 1 (fun w => (F.φ w) ^ ((3 : ℝ) / 4)) U :=
            ((F.contDiff_φ.mono (fun (_ : Point3) (h : _ ∈ U) => h.1)).of_le (by norm_num)).rpow_const_of_ne
              (fun w hw => hw.2.ne')
          have hq_cd : ContDiffOn ℝ 1 q U :=
            h1.div ((H.contDiff_h.mono (fun (_ : Point3) (h : _ ∈ U) => h.1)).of_le (by norm_num))
              (fun w hw => (H.h_pos w hw.1).ne')
          exact differentiableAt_of_contDiffOn hU_isOpen (by decide) hq_cd hzU
        exact hdiff.differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
        exact hq_grad_zero_U z (hball hz))
      hy (Metric.mem_ball_self hr)
  -- Show `S := {x ∈ D.Ω | q x = c₀}` is nonempty, open, and closed in `D.Ω`!
  have hq_cont_Ω : ContinuousOn q D.Ω :=
    ((F.contOn_φ.mono subset_closure).rpow_const (fun _ _ => Or.inr (by norm_num))).div
      (H.contOn_h.mono subset_closure) (fun y hy => (H.h_pos y hy).ne')
  have hS_ne : ∃ x ∈ D.Ω, q x = c₀ := by
    have hcont_x₁ : Tendsto q (𝓝[D.Ω] x₁) (𝓝 c₀) := by
      have hφ1 : Tendsto F.φ (𝓝[D.Ω] x₁) (𝓝 P.V) := by
        rw [← F.φ_Γ₁ x₁ hx₁]
        exact (F.contOn_φ x₁ (D.Γ₁_sub hx₁)).mono_left (nhdsWithin_mono x₁ subset_closure)
      have hh1 : Tendsto H.h (𝓝[D.Ω] x₁) (𝓝 1) := by
        rw [← H.h_Γ₁ x₁ hx₁]
        exact (H.contOn_h x₁ (D.Γ₁_sub hx₁)).mono_left (nhdsWithin_mono x₁ subset_closure)
      have hnum : Tendsto (fun y => (F.φ y) ^ ((3 : ℝ) / 4)) (𝓝[D.Ω] x₁) (𝓝 c₀) :=
        ((Real.continuous_rpow_const (by norm_num)).continuousAt.tendsto).comp hφ1
      have hdiv := hnum.div hh1 one_ne_zero
      rw [div_one] at hdiv
      exact hdiv.congr fun _ => rfl
    have : NeBot (𝓝[D.Ω] x₁) := mem_closure_iff_nhdsWithin_neBot.mp (D.Γ₁_sub hx₁)
    -- Pick a point `x₀ ∈ U` near `x₁` where `q x₀ > 0`; wait: near `x₁`, `q` is constant on any connected
    -- ball intersected with `D.Ω`? Wait: `D.Ω` near `x₁` might not be a ball, so instead show:
    -- `q` is locally constant on `U`, and every point of `D.Ω` with `q x = q x₀` is clopen in `D.Ω`!
    -- Even better: for ANY `x₀ ∈ U`, `S_{q x₀} := {x ∈ D.Ω | q x = q x₀}` is clopen in `D.Ω`!
    -- Since `D.Ω` is connected, `q` is CONSTANT on ALL of `D.Ω` (= `q x₀`)!
    -- Then taking the limit along `𝓝[D.Ω] x₁` gives `q x₀ = c₀`!!
    have hU_ne : U.Nonempty := by
      have hφ1 : Tendsto F.φ (𝓝[D.Ω] x₁) (𝓝 P.V) := by
        rw [← F.φ_Γ₁ x₁ hx₁]
        exact (F.contOn_φ x₁ (D.Γ₁_sub hx₁)).mono_left (nhdsWithin_mono x₁ subset_closure)
      have hev : ∀ᶠ y in 𝓝[D.Ω] x₁, 0 < F.φ y := hφ1.eventually (Ioi_mem_nhds P.hV)
      rcases (hev.and self_mem_nhdsWithin).exists with ⟨y, hypos, hyΩ⟩
      exact ⟨y, hyΩ, hypos⟩
    rcases hU_ne with ⟨x₀, hx₀U⟩
    set c1 : ℝ := q x₀
    have hc1_pos : 0 < c1 := div_pos (Real.rpow_pos_of_pos hx₀U.2 _) (H.h_pos x₀ hx₀U.1)
    have hq_const : ∀ x ∈ D.Ω, q x = c1 := by
      let S1 : Set Point3 := {x ∈ D.Ω | q x = c1}
      let S2 : Set Point3 := {x ∈ D.Ω | q x ≠ c1}
      have hS1_open : IsOpen S1 := by
        rw [isOpen_iff_mem_nhds]
        intro x ⟨hxΩ, hxq⟩
        have hxU : x ∈ U := by
          refine ⟨hxΩ, ?_⟩
          by_contra hle
          push Not at hle
          have h0 : F.φ x = 0 := le_antisymm hle (hpot x (subset_closure hxΩ)).1
          have hq0 : q x = 0 := by simp [q, h0, Real.zero_rpow (by norm_num : (3 : ℝ) / 4 ≠ 0)]
          linarith
        filter_upwards [D.isOpen_Ω.mem_nhds hxΩ, hq_loc_const x hxU] with y hyΩ hyq
        exact ⟨hyΩ, hyq.trans hxq⟩
      have hS2_open : IsOpen S2 := by
        rw [isOpen_iff_mem_nhds]
        intro x ⟨hxΩ, hxq⟩
        have hc : ContinuousAt q x := hq_cont_Ω.continuousAt (D.isOpen_Ω.mem_nhds hxΩ)
        filter_upwards [D.isOpen_Ω.mem_nhds hxΩ,
          hc.preimage_mem_nhds (isOpen_ne.mem_nhds hxq)] with y hyΩ hyq
        exact ⟨hyΩ, hyq⟩
      have hcov : D.Ω ⊆ S1 ∪ S2 := fun x hx => by
        by_cases h : q x = c1
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
      have hdisj : D.Ω ∩ (S1 ∩ S2) = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and,
          Set.mem_ofPred_eq, S1, S2]; tauto
      have hS2_empty : ¬(D.Ω ∩ S2).Nonempty := by
        intro hne2
        have hne1 : (D.Ω ∩ S1).Nonempty := ⟨x₀, hx₀U.1, hx₀U.1, rfl⟩
        have hconn := D.isConnected_Ω.isPreconnected S1 S2 hS1_open hS2_open hcov hne1 hne2
        rw [hdisj] at hconn
        exact hconn.ne_empty rfl
      intro x hx
      by_contra hne
      exact hS2_empty ⟨x, hx, hx, hne⟩
    have hc1_eq_c0 : c1 = c₀ := by
      have hconst_tend : Tendsto q (𝓝[D.Ω] x₁) (𝓝 c1) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (hq_const y hy).symm)
      exact tendsto_nhds_unique hconst_tend hcont_x₁
    exact ⟨x₀, hx₀U.1, hc1_eq_c0⟩
  -- Deduce `φ x = V * (x 2 / d)^(4/3)` everywhere on `D.Ω`!
  have hφ_exact : ∀ x ∈ D.Ω, F.φ x = P.V * (x 2 / G.d) ^ ((4 : ℝ) / 3) := by
    -- Re-use `hq_const` with `c₀`
    rcases hS_ne with ⟨x₀, hx₀Ω, hx₀q⟩
    have hq_all : ∀ x ∈ D.Ω, q x = c₀ := by
      let S1 : Set Point3 := {x ∈ D.Ω | q x = c₀}
      let S2 : Set Point3 := {x ∈ D.Ω | q x ≠ c₀}
      have hS1_open : IsOpen S1 := by
        rw [isOpen_iff_mem_nhds]
        intro x ⟨hxΩ, hxq⟩
        have hxU : x ∈ U := by
          refine ⟨hxΩ, ?_⟩
          by_contra hle; push Not at hle
          have h0 : F.φ x = 0 := le_antisymm hle (hpot x (subset_closure hxΩ)).1
          have hq0 : q x = 0 := by simp [q, h0, Real.zero_rpow (by norm_num : (3 : ℝ) / 4 ≠ 0)]
          linarith
        filter_upwards [D.isOpen_Ω.mem_nhds hxΩ, hq_loc_const x hxU] with y hyΩ hyq
        exact ⟨hyΩ, hyq.trans hxq⟩
      have hS2_open : IsOpen S2 := by
        rw [isOpen_iff_mem_nhds]
        intro x ⟨hxΩ, hxq⟩
        have hc : ContinuousAt q x := hq_cont_Ω.continuousAt (D.isOpen_Ω.mem_nhds hxΩ)
        filter_upwards [D.isOpen_Ω.mem_nhds hxΩ,
          hc.preimage_mem_nhds (isOpen_ne.mem_nhds hxq)] with y hyΩ hyq
        exact ⟨hyΩ, hyq⟩
      intro x hx
      by_contra hne
      have hconn := D.isConnected_Ω.isPreconnected S1 S2 hS1_open hS2_open
        (fun y hy => by by_cases h : q y = c₀; exact Or.inl ⟨hy, h⟩; exact Or.inr ⟨hy, h⟩)
        ⟨x₀, hx₀Ω, hx₀Ω, hx₀q⟩ ⟨x, hx, hx, hne⟩
      rcases hconn with ⟨y, _, ⟨_, h1⟩, ⟨_, h2⟩⟩
      exact h2 h1
    intro x hx
    have hqx := hq_all x hx
    have hh_pos : 0 < H.h x := H.h_pos x hx
    have hφ34 : (F.φ x) ^ ((3 : ℝ) / 4) = P.V ^ ((3 : ℝ) / 4) * H.h x := by
      have h1 : (F.φ x) ^ ((3 : ℝ) / 4) / H.h x = P.V ^ ((3 : ℝ) / 4) := hqx
      exact (div_eq_iff hh_pos.ne').mp h1
    have hpow := congrArg (fun t : ℝ => t ^ ((4 : ℝ) / 3)) hφ34
    rw [← Real.rpow_mul (hpot x (subset_closure hx)).1,
      show ((3 : ℝ) / 4) * ((4 : ℝ) / 3) = 1 by norm_num, Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg P.hV.le _) hh_pos.le,
      ← Real.rpow_mul P.hV.le, show ((3 : ℝ) / 4) * ((4 : ℝ) / 3) = 1 by norm_num,
      Real.rpow_one, G.h_eq_z x (subset_closure hx)] at hpow
    exact hpow
  exact hφ_exact

private lemma planar_cl_prod_eq (D : DiodeDomain) (P : PhysicalParams)
    (H : VacuumPotential D P.ε₀) (G : PlanarGeometry D H) (F : ColdKineticFlow D P)
    (hφ_exact : ∀ x ∈ D.Ω, F.φ x = P.V * (x 2 / G.d) ^ ((4 : ℝ) / 3)) :
    ∀ x ∈ D.Ω,
      P.ε₀ * Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * laplacian3 F.φ x =
        J_CL P.ε₀ P.e P.m P.V G.d := by
  -- Step 4b: Compute `ε₀ √(2e/m) √φ Δφ = J_CL` everywhere on `D.Ω`, and deduce `J = J_CL e3 2` a.e.
  -- and ballistic velocity support `v = √(2eφ/m) e3 2` a.e.!
  have hcl_prod : ∀ x ∈ D.Ω,
      P.ε₀ * Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * laplacian3 F.φ x =
        J_CL P.ε₀ P.e P.m P.V G.d := by
    intro x hx
    have hx2_pos : 0 < x 2 := by
      have hh := H.h_pos x hx
      rw [G.h_eq_z x (subset_closure hx)] at hh
      exact (div_pos_iff_of_pos_right G.hd).mp hh
    have hφ_nhds : F.φ =ᶠ[𝓝 x] fun y : Point3 => P.V * (y 2 / G.d) ^ ((4 : ℝ) / 3) := by
      filter_upwards [D.isOpen_Ω.mem_nhds hx] with y hy
      exact hφ_exact y hy
    have hlap_cl : laplacian3 F.φ x = (4 / 9 : ℝ) * (P.V / G.d ^ 2) * (x 2 / G.d) ^ (-(2 : ℝ) / 3) := by
      unfold laplacian3
      rw [Fin.sum_univ_three]
      have hcoord : ∀ (i : Fin 3) (y : Point3), y ∈ D.Ω →
          partial3 i F.φ y =
            if i = 2 then (4 / 3 : ℝ) * (P.V / G.d) * (y 2 / G.d) ^ ((1 : ℝ) / 3) else 0 := by
        intro i y hy
        have hy2_pos : 0 < y 2 := by
          have hh := H.h_pos y hy
          rw [G.h_eq_z y (subset_closure hy)] at hh
          exact (div_pos_iff_of_pos_right G.hd).mp hh
        have hyn : F.φ =ᶠ[𝓝 y] fun z : Point3 => P.V * (z 2 / G.d) ^ ((4 : ℝ) / 3) := by
          filter_upwards [D.isOpen_Ω.mem_nhds hy] with z hz
          exact hφ_exact z hz
        rw [partial3_congr_nhds i hyn]
        have hd_inner : DifferentiableAt ℝ (fun z : Point3 => z 2 / G.d) y :=
          differentiableAt_div_point3 (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt
            (differentiableAt_const G.d) G.hd.ne'
        have hd_pow : HasDerivAt (fun t : ℝ => P.V * t ^ ((4 : ℝ) / 3))
            (P.V * ((4 / 3 : ℝ) * (y 2 / G.d) ^ ((1 : ℝ) / 3))) (y 2 / G.d) := by
          have h1 := Real.hasDerivAt_rpow_const (p := (4 : ℝ) / 3) (Or.inl (div_pos hy2_pos G.hd).ne')
          have hexp : (4 : ℝ) / 3 - 1 = (1 : ℝ) / 3 := by norm_num
          rw [hexp] at h1
          exact h1.const_mul P.V
        rw [partial3_comp_real i hd_pow hd_inner]
        have hpi : partial3 i (fun z : Point3 => z 2 / G.d) y = if i = 2 then 1 / G.d else 0 := by
          have hfun : (fun z : Point3 => z 2 / G.d) =
              fun z => (1 / G.d) * (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) z) := by
            ext z; simp [div_eq_mul_inv, mul_comm, EuclideanSpace.proj]
          rw [hfun, partial3_const_mul i _ _ (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt]
          unfold partial3
          rw [(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.fderiv]
          fin_cases i <;> simp [e3, EuclideanSpace.proj]
        rw [hpi]
        split_ifs <;> ring
      have hp0 : partial3 0 (partial3 0 F.φ) x = 0 := by
        have h0 : partial3 0 F.φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [D.isOpen_Ω.mem_nhds hx] with y hy
          simpa using hcoord 0 y hy
        rw [partial3_congr_nhds 0 h0, partial3_const]
      have hp1 : partial3 1 (partial3 1 F.φ) x = 0 := by
        have h1 : partial3 1 F.φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [D.isOpen_Ω.mem_nhds hx] with y hy
          simpa using hcoord 1 y hy
        rw [partial3_congr_nhds 1 h1, partial3_const]
      have hp2 : partial3 2 (partial3 2 F.φ) x =
          (4 / 9 : ℝ) * (P.V / G.d ^ 2) * (x 2 / G.d) ^ (-(2 : ℝ) / 3) := by
        have h2 : partial3 2 F.φ =ᶠ[𝓝 x]
            fun y : Point3 => (4 / 3 : ℝ) * (P.V / G.d) * (y 2 / G.d) ^ ((1 : ℝ) / 3) := by
          filter_upwards [D.isOpen_Ω.mem_nhds hx] with y hy
          simpa using hcoord 2 y hy
        rw [partial3_congr_nhds 2 h2]
        have hd_inner : DifferentiableAt ℝ (fun z : Point3 => z 2 / G.d) x :=
          differentiableAt_div_point3 (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt
            (differentiableAt_const G.d) G.hd.ne'
        have hd_pow : HasDerivAt (fun t : ℝ => (4 / 3 : ℝ) * (P.V / G.d) * t ^ ((1 : ℝ) / 3))
            ((4 / 3 : ℝ) * (P.V / G.d) * ((1 / 3 : ℝ) * (x 2 / G.d) ^ (-(2 : ℝ) / 3))) (x 2 / G.d) := by
          have h1 := Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 3) (Or.inl (div_pos hx2_pos G.hd).ne')
          have hexp : (1 : ℝ) / 3 - 1 = -(2 : ℝ) / 3 := by norm_num
          rw [hexp] at h1
          exact h1.const_mul _
        rw [partial3_comp_real 2 hd_pow hd_inner]
        have hpi2 : partial3 2 (fun z : Point3 => z 2 / G.d) x = 1 / G.d := by
          have hfun : (fun z : Point3 => z 2 / G.d) =
              fun z => (1 / G.d) * (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) z) := by
            ext z; simp [div_eq_mul_inv, mul_comm, EuclideanSpace.proj]
          rw [hfun, partial3_const_mul 2 _ _ (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt]
          unfold partial3
          rw [(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.fderiv]
          simp [e3, EuclideanSpace.proj]
        rw [hpi2]
        ring
      rw [hp0, hp1, hp2]; ring
    rw [hφ_exact x hx, hlap_cl, Real.sqrt_mul P.hV.le, Real.sqrt_eq_rpow P.V,
      Real.sqrt_eq_rpow ((x 2 / G.d) ^ ((4 : ℝ) / 3)), ← Real.rpow_mul (div_pos hx2_pos G.hd).le]
    have hpow_z : (x 2 / G.d) ^ ((4 : ℝ) / 3 * (1 / 2)) * (x 2 / G.d) ^ (-(2 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add (div_pos hx2_pos G.hd)]; norm_num
    have hpow_V : P.V ^ ((1 : ℝ) / 2) * P.V = P.V ^ ((3 : ℝ) / 2) := by
      conv_lhs => rhs; rw [← Real.rpow_one P.V]
      rw [← Real.rpow_add P.hV]; norm_num
    unfold J_CL
    calc P.ε₀ * Real.sqrt (2 * P.e / P.m) *
          (P.V ^ ((1 : ℝ) / 2) * (x 2 / G.d) ^ ((4 : ℝ) / 3 * (1 / 2))) *
          ((4 / 9 : ℝ) * (P.V / G.d ^ 2) * (x 2 / G.d) ^ (-(2 : ℝ) / 3))
        = (4 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) *
          ((P.V ^ ((1 : ℝ) / 2) * P.V) / G.d ^ 2) *
          ((x 2 / G.d) ^ ((4 : ℝ) / 3 * (1 / 2)) * (x 2 / G.d) ^ (-(2 : ℝ) / 3)) := by ring
      _ = (4 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) * (P.V ^ ((3 : ℝ) / 2) / G.d ^ 2) := by
          rw [hpow_V, hpow_z, mul_one]
  exact hcl_prod

private lemma planar_rigidity_J_axial (D : DiodeDomain) (P : PhysicalParams)
    (H : VacuumPotential D P.ε₀) (G : PlanarGeometry D H) (C : CoareaSlicing D H)
    (F : ColdKineticFlow D P)
    (hInt_wJ : IntegrableOn (fun x => ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * ‖F.J x‖) D.Ω volume)
    (hint_w_half : (∫ t in (0 : ℝ)..1, (t ^ (-(1 : ℝ) / 3) - 1)) = 1 / 2)
    (hslice_eq : F.I * G.d * (1 / 2) = ∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * ‖F.J x‖) :
    ∀ᵐ x ∂(volume.restrict D.Ω), F.J x = ‖F.J x‖ • e3 2 := by
  have hflux := lem_1_nonrel_equipotential_flux D P H C F
  have hJ_in : IntegrableOn (fun x => ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * inner ℝ (F.J x) (e3 2))
      D.Ω volume := by
    have hmeas : AEStronglyMeasurable
        (fun x => ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * inner ℝ (F.J x) (e3 2))
        (volume.restrict D.Ω) := by
      have hc : ContinuousOn (fun x => ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * inner ℝ (F.J x) (e3 2)) D.Ω :=
        (((H.contOn_h.mono subset_closure).rpow_const fun x hx => Or.inl (H.h_pos x hx).ne').sub
          continuousOn_const).mul ((F.contOn_J.mono subset_closure).inner continuousOn_const)
      exact hc.aestronglyMeasurable D.isOpen_Ω.measurableSet
    refine hInt_wJ.mono' hmeas ?_
    filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet] with x hx
    have hw0 : 0 ≤ (H.h x) ^ (-(1 : ℝ) / 3) - 1 := by
      have h1 : (1 : ℝ) ≤ (H.h x) ^ (-(1 : ℝ) / 3) := by
        rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg (H.h_pos x hx).le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos (H.h_pos x hx) _)).mpr
          (Real.rpow_le_one (H.h_pos x hx).le (H.h_lt_one x hx).le (by norm_num))
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
    have hcs : |inner ℝ (F.J x) (e3 2)| ≤ ‖F.J x‖ := by
      simpa [norm_e3] using abs_real_inner_le_norm (F.J x) (e3 2)
    exact mul_le_mul_of_nonneg_left hcs hw0
  have hInt_gap : IntegrableOn
      (fun x => (G.d * ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (‖F.J x‖ - inner ℝ (F.J x) (e3 2))) *
        ‖grad3 H.h x‖) D.Ω volume := by
    refine IntegrableOn.congr_fun (hInt_wJ.sub hJ_in) (fun x hx => ?_) D.isOpen_Ω.measurableSet
    dsimp only [Pi.sub_apply]
    rw [(grad3_planar_h D H G hx).2]
    have hd_ne : G.d ≠ 0 := G.hd.ne'
    field_simp
  have hcoarea_gap := C.coarea_eq
    (fun x => G.d * ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (‖F.J x‖ - inner ℝ (F.J x) (e3 2))) hInt_gap
  have hgap_int_zero : ∫ t in (0 : ℝ)..1,
      ∫ x, G.d * ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (‖F.J x‖ - inner ℝ (F.J x) (e3 2)) ∂(C.muSlice t) = 0 := by
    have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by
      rw [ae_iff]
      have : {t : ℝ | ¬t ≠ 1} = {(1 : ℝ)} := by ext t; simp
      rw [this]; exact measure_singleton 1
    have hcoarea_norm : ∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * ‖F.J x‖ =
        ∫ t in (0 : ℝ)..1, ∫ x, G.d * ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * ‖F.J x‖ ∂(C.muSlice t) := by
      have h1 := C.coarea_eq (fun x => G.d * ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * ‖F.J x‖)
        (hInt_wJ.congr_fun (fun x hx => by
          rw [(grad3_planar_h D H G hx).2]; have hd_ne := G.hd.ne'; field_simp)
          D.isOpen_Ω.measurableSet)
      rw [← h1]
      refine setIntegral_congr_fun D.isOpen_Ω.measurableSet fun x hx => ?_
      rw [(grad3_planar_h D H G hx).2]; have hd_ne := G.hd.ne'; field_simp
    have hunit_e3 : ∀ x ∈ D.Ω, (1 / ‖grad3 H.h x‖) • grad3 H.h x = e3 2 := fun x hx => by
      rw [(grad3_planar_h D H G hx).2, (grad3_planar_h D H G hx).1, smul_smul]
      have hd_ne : G.d ≠ 0 := G.hd.ne'
      field_simp; exact one_smul ℝ (e3 2)
    have hslice_in : ∫ t in (0 : ℝ)..1,
        ∫ x, G.d * ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * inner ℝ (F.J x) (e3 2) ∂(C.muSlice t) =
        F.I * G.d * (1 / 2) := by
      rw [← hint_w_half, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      have h1 := (ae_restrict_iff' measurableSet_Ioo).mp hflux
      filter_upwards [h1, hne1] with t ht htn1 hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem
      have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 htn1⟩
      have hfeq := (ht ht_oo).1
      have hslice_eq : ∫ x, G.d * ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * inner ℝ (F.J x) (e3 2)
          ∂(C.muSlice t) =
          (G.d * (t ^ (-(1 : ℝ) / 3) - 1)) *
            ∫ x, inner ℝ (F.J x) ((1 / ‖grad3 H.h x‖) • grad3 H.h x) ∂(C.muSlice t) := by
        have hc : ∫ x, G.d * ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * inner ℝ (F.J x) (e3 2) ∂(C.muSlice t) =
            ∫ x, (G.d * (t ^ (-(1 : ℝ) / 3) - 1)) *
              inner ℝ (F.J x) ((1 / ‖grad3 H.h x‖) • grad3 H.h x) ∂(C.muSlice t) := by
          refine integral_congr_ae ?_
          filter_upwards [C.supported_slice t ht_oo] with x hx
          rw [hx.2, hunit_e3 x hx.1]
        rw [hc, integral_const_mul]
      rw [hslice_eq, ← hfeq]; ring
    have hInt_n_sl := (C.coarea_integrable_slice
      (fun x => G.d * ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * ‖F.J x‖)
      (hInt_wJ.congr_fun (fun x hx => by
        rw [(grad3_planar_h D H G hx).2]; have hd_ne := G.hd.ne'; field_simp)
        D.isOpen_Ω.measurableSet))
    have hInt_i_sl := (C.coarea_integrable_slice
      (fun x => G.d * ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * inner ℝ (F.J x) (e3 2))
      (hJ_in.congr_fun (fun x hx => by
        rw [(grad3_planar_h D H G hx).2]; have hd_ne := G.hd.ne'; field_simp)
        D.isOpen_Ω.measurableSet))
    have hsub_sl : ∫ t in (0 : ℝ)..1,
        ∫ x, G.d * ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (‖F.J x‖ - inner ℝ (F.J x) (e3 2)) ∂(C.muSlice t) =
        (∫ t in (0 : ℝ)..1, ∫ x, G.d * ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * ‖F.J x‖ ∂(C.muSlice t)) -
        (∫ t in (0 : ℝ)..1, ∫ x, G.d * ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * inner ℝ (F.J x) (e3 2) ∂(C.muSlice t)) := by
      rw [← intervalIntegral.integral_sub hInt_n_sl.2 hInt_i_sl.2]
      refine intervalIntegral.integral_congr_ae ?_
      have h1 := (ae_restrict_iff' measurableSet_Ioo).mp hInt_n_sl.1
      have h2 := (ae_restrict_iff' measurableSet_Ioo).mp hInt_i_sl.1
      filter_upwards [h1, h2, hne1] with t ht1 ht2 htn1 hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem
      have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 htn1⟩
      rw [← integral_sub (ht1 ht_oo) (ht2 ht_oo)]
      refine integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [hsub_sl, ← hcoarea_norm, hslice_in, hslice_eq, sub_self]
  rw [hgap_int_zero] at hcoarea_gap
  have hgap_ae0 := (integral_eq_zero_iff_of_nonneg_ae
    (by
      filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet] with x hx
      have hw0 : 0 ≤ (H.h x) ^ (-(1 : ℝ) / 3) - 1 := by
        have h1 : (1 : ℝ) ≤ (H.h x) ^ (-(1 : ℝ) / 3) := by
          rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg (H.h_pos x hx).le]
          exact (one_le_inv₀ (Real.rpow_pos_of_pos (H.h_pos x hx) _)).mpr
            (Real.rpow_le_one (H.h_pos x hx).le (H.h_lt_one x hx).le (by norm_num))
        linarith
      have hcs : inner ℝ (F.J x) (e3 2) ≤ ‖F.J x‖ := by
        simpa [norm_e3] using real_inner_le_norm (F.J x) (e3 2)
      have h1 : 0 ≤ G.d * ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (‖F.J x‖ - inner ℝ (F.J x) (e3 2)) := by
        have := G.hd; linarith [mul_nonneg (mul_nonneg this.le hw0) (sub_nonneg.mpr hcs)]
      exact mul_nonneg h1 (norm_nonneg _))
    hInt_gap).mp hcoarea_gap
  filter_upwards [hgap_ae0, ae_restrict_mem D.isOpen_Ω.measurableSet] with x hx hmem
  rw [(grad3_planar_h D H G hmem).2] at hx
  have hw_pos : 0 < (H.h x) ^ (-(1 : ℝ) / 3) - 1 := by
    have h1 : (1 : ℝ) < (H.h x) ^ (-(1 : ℝ) / 3) := by
      rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg (H.h_pos x hmem).le]
      exact (one_lt_inv₀ (Real.rpow_pos_of_pos (H.h_pos x hmem) _)).mpr
        (Real.rpow_lt_one (H.h_pos x hmem).le (H.h_lt_one x hmem) (by norm_num))
    linarith
  have hcoeff_pos : 0 < G.d * ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (1 / G.d) := by
    have := G.hd; positivity
  have hrearr : (G.d * ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (‖F.J x‖ - inner ℝ (F.J x) (e3 2))) *
      (1 / G.d) =
      (G.d * ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (1 / G.d)) * (‖F.J x‖ - inner ℝ (F.J x) (e3 2)) := by
    ring
  rw [hrearr] at hx
  have hin_eq : inner ℝ (F.J x) (e3 2) = ‖F.J x‖ := by
    linarith [(mul_eq_zero.mp hx).resolve_left hcoeff_pos.ne']
  have hsq : ‖F.J x - ‖F.J x‖ • e3 2‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
      norm_e3, mul_one, hin_eq]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma planar_rigidity_ballistic (D : DiodeDomain) (P : PhysicalParams)
    (H : VacuumPotential D P.ε₀) (G : PlanarGeometry D H) (F : ColdKineticFlow D P)
    (hcl_prod : ∀ x ∈ D.Ω,
      P.ε₀ * Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * laplacian3 F.φ x =
        J_CL P.ε₀ P.e P.m P.V G.d)
    (hae_J_eq : ∀ᵐ x ∂(volume.restrict D.Ω), F.J x = J_CL P.ε₀ P.e P.m P.V G.d • e3 2) :
    ∀ᵐ x ∂(volume.restrict D.Ω), ∀ᵐ v ∂(F.f x),
      v = Real.sqrt (2 * P.e * F.φ x / P.m) • e3 2 := by
  -- Step 4c: Ballistic velocity support `v = √(2eφ/m) • e3 2` a.e.
  have hae_vel : ∀ᵐ x ∂(volume.restrict D.Ω), ∀ᵐ v ∂(F.f x),
      v = Real.sqrt (2 * P.e * F.φ x / P.m) • e3 2 := by
    filter_upwards [hae_J_eq, ae_restrict_mem D.isOpen_Ω.measurableSet] with x hxJ hx
    have : IsFiniteMeasure (F.f x) := F.finite_f x hx
    set v0 : ℝ := Real.sqrt (2 * P.e * F.φ x / P.m)
    have hv0_nonneg : 0 ≤ v0 := Real.sqrt_nonneg _
    have he3 : ‖e3 2‖ = 1 := norm_e3 2
    -- Compute `∫ (v0 - ⟨v, e3 2⟩) ∂(F.f x) = 0`!
    have hgauss : P.e * F.n x = P.ε₀ * laplacian3 F.φ x := by
      rw [F.gauss_law x hx]; have := P.hε₀.ne'; field_simp
    have hv0_eq : v0 = Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) := by
      unfold v0
      rw [show 2 * P.e * F.φ x / P.m = (2 * P.e / P.m) * F.φ x by ring,
        Real.sqrt_mul (by have := P.he; have := P.hm; positivity)]
    have hint_e3 : ∫ v, inner ℝ v (e3 2) ∂(F.f x) = v0 * F.n x := by
      have h1 : P.e * ∫ v, inner ℝ v (e3 2) ∂(F.f x) = inner ℝ (F.J x) (e3 2) := by
        rw [F.J_eq x hx, inner_smul_left, conj_trivial]
        have hlin : inner ℝ (e3 2) (∫ v, v ∂(F.f x)) = ∫ v, inner ℝ (e3 2) v ∂(F.f x) :=
          ((innerSL ℝ (e3 2)).integral_comp_comm (F.int_v x hx)).symm
        rw [real_inner_comm (e3 2) (∫ v, v ∂(F.f x)), hlin]
        congr 1; apply integral_congr_ae; exact Eventually.of_forall fun v => real_inner_comm (e3 2) v
      rw [hxJ, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, he3, one_pow, mul_one] at h1
      have h2 : J_CL P.ε₀ P.e P.m P.V G.d = P.e * (v0 * F.n x) := by
        rw [← hcl_prod x hx, hv0_eq,
          show P.ε₀ * Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * laplacian3 F.φ x =
            Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * (P.ε₀ * laplacian3 F.φ x) by ring,
          ← hgauss]
        ring
      rw [h2] at h1
      exact mul_left_cancel₀ P.he.ne' h1
    have hInt_in : Integrable (fun v : Point3 => inner ℝ v (e3 2)) (F.f x) :=
      ((innerSL ℝ (e3 2)).integrable_comp (F.int_v x hx)).congr
        (Eventually.of_forall fun v => real_inner_comm v (e3 2))
    have hzero_int : ∫ v, (v0 - inner ℝ v (e3 2)) ∂(F.f x) = 0 := by
      rw [integral_sub (integrable_const v0) hInt_in, integral_const, smul_eq_mul,
        Measure.real_def, ← F.n_eq x hx, mul_comm, hint_e3, sub_self]
    have hnonneg_ae : ∀ᵐ v ∂(F.f x), 0 ≤ v0 - inner ℝ v (e3 2) := by
      filter_upwards [F.energy_cap x hx] with v hv
      have hv_le : ‖v‖ ≤ v0 := by
        have hvsq : ‖v‖ ^ 2 ≤ 2 * P.e * F.φ x / P.m := by
          rw [le_div_iff₀ P.hm]; linarith
        calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
          _ ≤ v0 := Real.sqrt_le_sqrt hvsq
      have hcs : inner ℝ v (e3 2) ≤ ‖v‖ := by
        simpa [he3] using real_inner_le_norm v (e3 2)
      linarith
    have hae_in := (integral_eq_zero_iff_of_nonneg_ae hnonneg_ae
      ((integrable_const v0).sub hInt_in)).mp hzero_int
    filter_upwards [hae_in, F.energy_cap x hx] with v hv_in hv_cap
    have hv_le : ‖v‖ ≤ v0 := by
      have hvsq : ‖v‖ ^ 2 ≤ 2 * P.e * F.φ x / P.m := by
        rw [le_div_iff₀ P.hm]; linarith
      calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
        _ ≤ v0 := Real.sqrt_le_sqrt hvsq
    have hin_eq : inner ℝ v (e3 2) = v0 := by
      simp only [Pi.zero_apply] at hv_in; linarith
    have hsq : ‖v - v0 • e3 2‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hv0_nonneg,
        he3, mul_one, hin_eq]
      nlinarith [mul_self_le_mul_self (norm_nonneg v) hv_le]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
  exact hae_vel

/-- Theorem 1 (`thm:planar`): Exact 3D Planar and Periodic-Patch Child–Langmuir Law and Rigidity. -/
theorem thm_1_planar_child_langmuir (D : DiodeDomain) (P : PhysicalParams)
    (H : VacuumPotential D P.ε₀) (G : PlanarGeometry D H) (C : CoareaSlicing D H)
    (F : ColdKineticFlow D P) :
    -- (1) Exact 3D deficit inequality (eq:thm1-deficit)
    (F.I + (16 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) * G.d ^ (-(2 : ℝ) / 3) *
      (∫ x in D.Ω, ((x 2) ^ (-(1 : ℝ) / 3) - G.d ^ (-(1 : ℝ) / 3)) * (x 2) ^ 2 *
        ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / y 2) x‖ ^ 2) ≤
      I_CL P.ε₀ P.e P.m P.V G.d G.A) ∧
    -- (2) Unconditional ceiling I ≤ I_CL
    F.I ≤ I_CL P.ε₀ P.e P.m P.V G.d G.A ∧
    -- (3) Rigidity: when Γ₁ is nonempty and I = I_CL, φ = V (z/d)^(4/3) everywhere in Ω,
    -- J = J_CL e_3 a.e., and f(x, ·) is supported on the ballistic velocity √(2eφ/m) e_3 a.e.
    (D.Γ₁.Nonempty → F.I = I_CL P.ε₀ P.e P.m P.V G.d G.A →
      (∀ x ∈ D.Ω, F.φ x = P.V * (x 2 / G.d) ^ ((4 : ℝ) / 3)) ∧
      (∀ᵐ x ∂(volume.restrict D.Ω), F.J x = J_CL P.ε₀ P.e P.m P.V G.d • e3 2) ∧
      (∀ᵐ x ∂(volume.restrict D.Ω), ∀ᵐ v ∂(F.f x),
        v = Real.sqrt (2 * P.e * F.φ x / P.m) • e3 2)) := by
  have hpot := lem_1_nonrel_potential_bounds D P H F
  have hJ_bd := lem_1_nonrel_J_bound D P H F
  have hlap_nonneg : ∀ x ∈ D.Ω, 0 ≤ laplacian3 F.φ x := fun x hx => by
    rw [F.gauss_law x hx, F.n_eq x hx]
    exact mul_nonneg (div_nonneg P.he.le P.hε₀.le) ENNReal.toReal_nonneg
  have ⟨hInt1, hInt2, hmaster⟩ := prop_1_master_half D P.hε₀ P.hV H
    F.contOn_φ F.contDiff_φ F.contOn_grad_φ
    (fun x hx => (hpot x hx).1) hlap_nonneg F.φ_Γ₀ (fun x hx => (F.φ_Γ₁ x hx).le) F.φ_ΓN
    F.grad_φ_Γ₀_nonpos F.int_grad_φ_Γ₀ F.int_lap_φ F.int_grad_sq_φ
  have hconst_pos : 0 < P.ε₀ * Real.sqrt (2 * P.e / P.m) := by
    have := P.hε₀; have := P.he; have := P.hm; positivity
  -- Integrability of `(h^(-1/3) - 1) * ‖J‖` bounded by `ε₀ √(2e/m) * (h^(-1/3) - 1) √φ Δφ`
  have hInt_wJ : IntegrableOn (fun x => ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * ‖F.J x‖) D.Ω volume := by
    have hmeas : AEStronglyMeasurable (fun x => ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * ‖F.J x‖)
        (volume.restrict D.Ω) := by
      have hc : ContinuousOn (fun x => ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * ‖F.J x‖) D.Ω :=
        (((H.contOn_h.mono subset_closure).rpow_const fun x hx => Or.inl (H.h_pos x hx).ne').sub
          continuousOn_const).mul (F.contOn_J.mono subset_closure).norm
      exact hc.aestronglyMeasurable D.isOpen_Ω.measurableSet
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
  -- Integral of `t^(-1/3) - 1` on `[0, 1]` equals `1/2`
  have hint_w_half : (∫ t in (0 : ℝ)..1, (t ^ (-(1 : ℝ) / 3) - 1)) = 1 / 2 := by
    have h := integral_wp_eq (p := 1 / 2) (by norm_num) (by norm_num)
    have hwp : ∀ t : ℝ, wp (1 / 2) t = 3 * (t ^ (-(1 : ℝ) / 3) - 1) := fun t => by
      unfold wp
      rw [ite_eq_right (by norm_num : (1 / 2 : ℝ) ≠ 1 / 3)]
      have h1 : (3 * (1 / 2 : ℝ) - 1) / ((1 / 2 : ℝ) + 1) = (1 : ℝ) / 3 := by norm_num
      rw [h1, show -((1 : ℝ) / 3) = -(1 : ℝ) / 3 by ring]; ring
    simp_rw [hwp] at h
    rw [intervalIntegral.integral_const_mul] at h
    linarith
  have hg_int : IntervalIntegrable (fun t : ℝ => t ^ (-(1 : ℝ) / 3) - 1) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).sub intervalIntegrable_const
  have hslice := planar_coarea_weight_ge D H G C F.contDiff_J F.contOn_J F.div_J F.J_ΓN
    F.int_J_Γ₁ F.I_eq
    (g := fun t => t ^ (-(1 : ℝ) / 3) - 1)
    (fun t ht => by
      have h1 : (1 : ℝ) ≤ t ^ (-(1 : ℝ) / 3) := by
        rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg ht.1.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos ht.1 _)).mpr
          (Real.rpow_le_one ht.1.le ht.2.le (by norm_num))
      linarith)
    hg_int hInt_wJ
  rw [hint_w_half] at hslice
  -- Chain `I * (d/2) ≤ ∫_Ω (h^(-1/3)-1) ‖J‖ ≤ ε₀ √(2e/m) ∫_Ω (h^(-1/3)-1) √φ Δφ`
  have hJ_int_le : ∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * ‖F.J x‖ ≤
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
  -- Rewrite the gradient deficit integral in terms of `z = x 2`
  have hgrad_def_eq : ∀ x ∈ D.Ω,
      ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (H.h x) ^ 2 *
        ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / H.h y) x‖ ^ 2 =
      G.d ^ ((1 : ℝ) / 3) * (((x 2) ^ (-(1 : ℝ) / 3) - G.d ^ (-(1 : ℝ) / 3)) * (x 2) ^ 2 *
        ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / y 2) x‖ ^ 2) := by
    intro x hx
    have hx2_pos : 0 < x 2 := by
      have hh := H.h_pos x hx
      rw [G.h_eq_z x (subset_closure hx)] at hh
      exact (div_pos_iff_of_pos_right G.hd).mp hh
    have hquot : (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / H.h y) =ᶠ[𝓝 x]
        fun y => G.d * ((F.φ y) ^ ((3 : ℝ) / 4) / y 2) := by
      filter_upwards [D.isOpen_Ω.mem_nhds hx] with y hy
      rw [G.h_eq_z y (subset_closure hy)]
      have hd_ne : G.d ≠ 0 := G.hd.ne'
      field_simp
    have hdu : DifferentiableAt ℝ (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / y 2) x := by
      have hdu1 : DifferentiableAt ℝ (fun y => (F.φ y) ^ ((3 : ℝ) / 4)) x := by
        rcases eq_or_lt_of_le (hpot x (subset_closure hx)).1 with h0 | hpos
        · have h := (hasFDerivAt_rpow_zero_of_isLocalMin D.isOpen_Ω F.contDiff_φ
            (fun y hy => (hpot y (subset_closure hy)).1) (p := 1 / 2) (by norm_num) hx h0.symm).2
          have h34 : ((1 / 2 : ℝ) + 1) / 2 = (3 : ℝ) / 4 := by norm_num
          rw [h34] at h
          exact h.differentiableAt
        · exact ((Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 4) (Or.inl hpos.ne')).comp_hasFDerivAt x
            (differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) F.contDiff_φ hx).hasFDerivAt).differentiableAt
      have hproj : DifferentiableAt ℝ (fun y : Point3 => y 2) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt
      exact differentiableAt_div_point3 hdu1 hproj hx2_pos.ne'
    have hgrad_scale : grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / H.h y) x =
        G.d • grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / y 2) x := by
      have h1 : grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / H.h y) x =
          grad3 (fun y => G.d * ((F.φ y) ^ ((3 : ℝ) / 4) / y 2)) x := by
        ext i; exact partial3_congr_nhds i hquot
      rw [h1, grad3_const_mul G.d _ hdu]
    rw [hgrad_scale, norm_smul, Real.norm_of_nonneg G.hd.le, mul_pow,
      G.h_eq_z x (subset_closure hx), div_pow, Real.div_rpow hx2_pos.le G.hd.le]
    have hd_ne : G.d ≠ 0 := G.hd.ne'
    have hdp_eq : G.d ^ ((1 : ℝ) / 3) * G.d ^ (-(1 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add G.hd]; norm_num
    have hdp_div : (x 2) ^ (-(1 : ℝ) / 3) / G.d ^ (-(1 : ℝ) / 3) =
        G.d ^ ((1 : ℝ) / 3) * (x 2) ^ (-(1 : ℝ) / 3) := by
      rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg G.hd.le, div_inv_eq_mul, mul_comm]
    rw [hdp_div]
    calc (G.d ^ ((1 : ℝ) / 3) * (x 2) ^ (-(1 : ℝ) / 3) - 1) * ((x 2) ^ 2 / G.d ^ 2) *
          (G.d ^ 2 * ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / y 2) x‖ ^ 2)
        = (G.d ^ ((1 : ℝ) / 3) * (x 2) ^ (-(1 : ℝ) / 3) - G.d ^ ((1 : ℝ) / 3) * G.d ^ (-(1 : ℝ) / 3)) *
          ((x 2) ^ 2 / G.d ^ 2) * (G.d ^ 2 * ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / y 2) x‖ ^ 2) := by
            rw [hdp_eq]
      _ = G.d ^ ((1 : ℝ) / 3) * (((x 2) ^ (-(1 : ℝ) / 3) - G.d ^ (-(1 : ℝ) / 3)) * (x 2) ^ 2 *
          ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / y 2) x‖ ^ 2) := by field_simp
  have hdef_int_eq :
      ∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (H.h x) ^ 2 *
        ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / H.h y) x‖ ^ 2 =
      G.d ^ ((1 : ℝ) / 3) *
        ∫ x in D.Ω, ((x 2) ^ (-(1 : ℝ) / 3) - G.d ^ (-(1 : ℝ) / 3)) * (x 2) ^ 2 *
          ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / y 2) x‖ ^ 2 := by
    rw [setIntegral_congr_fun D.isOpen_Ω.measurableSet hgrad_def_eq, integral_const_mul]
  -- Assemble the deficit inequality
  have hdeficit :
      F.I + (16 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) * G.d ^ (-(2 : ℝ) / 3) *
        (∫ x in D.Ω, ((x 2) ^ (-(1 : ℝ) / 3) - G.d ^ (-(1 : ℝ) / 3)) * (x 2) ^ 2 *
          ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / y 2) x‖ ^ 2) ≤
      I_CL P.ε₀ P.e P.m P.V G.d G.A := by
    have hcomb :
        F.I * G.d * (1 / 2) +
          (8 / 9 : ℝ) * (P.ε₀ * Real.sqrt (2 * P.e / P.m)) *
            (∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (H.h x) ^ 2 *
              ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / H.h y) x‖ ^ 2) ≤
        (2 / 9 : ℝ) * (P.ε₀ * Real.sqrt (2 * P.e / P.m)) * P.V ^ ((3 : ℝ) / 2) * (G.A / G.d) := by
      have h1 : P.ε₀ * Real.sqrt (2 * P.e / P.m) *
          ((∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * Real.sqrt (F.φ x) * laplacian3 F.φ x) +
            (8 / 9 : ℝ) * (∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (H.h x) ^ 2 *
              ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / H.h y) x‖ ^ 2)) ≤
          P.ε₀ * Real.sqrt (2 * P.e / P.m) * ((2 / 9 : ℝ) * P.V ^ ((3 : ℝ) / 2) * (H.Cvac / P.ε₀)) :=
        mul_le_mul_of_nonneg_left hmaster hconst_pos.le
      rw [G.Cvac_planar] at h1
      have hε₀_ne : P.ε₀ ≠ 0 := P.hε₀.ne'
      have hca : P.ε₀ * G.A / G.d / P.ε₀ = G.A / G.d := by field_simp
      rw [hca] at h1
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (by have := G.hd; positivity : 0 ≤ 2 / G.d)
    rw [hdef_int_eq] at hmul
    have hd_pow : (2 / G.d) * ((8 / 9 : ℝ) * (P.ε₀ * Real.sqrt (2 * P.e / P.m)) * G.d ^ ((1 : ℝ) / 3)) =
        (16 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) * G.d ^ (-(2 : ℝ) / 3) := by
      have hdp : G.d ^ ((1 : ℝ) / 3) / G.d = G.d ^ (-(2 : ℝ) / 3) := by
        conv_lhs => rhs; rw [← Real.rpow_one G.d]
        rw [← Real.rpow_sub G.hd]
        congr 1; norm_num
      have hd_ne : G.d ≠ 0 := G.hd.ne'
      calc (2 / G.d) * ((8 / 9 : ℝ) * (P.ε₀ * Real.sqrt (2 * P.e / P.m)) * G.d ^ ((1 : ℝ) / 3))
          = (16 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) * (G.d ^ ((1 : ℝ) / 3) / G.d) := by
            field_simp; ring
        _ = (16 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) * G.d ^ (-(2 : ℝ) / 3) := by rw [hdp]
    have hicl : (2 / G.d) * ((2 / 9 : ℝ) * (P.ε₀ * Real.sqrt (2 * P.e / P.m)) *
        P.V ^ ((3 : ℝ) / 2) * (G.A / G.d)) = I_CL P.ε₀ P.e P.m P.V G.d G.A := by
      unfold I_CL J_CL
      have hd_ne : G.d ≠ 0 := G.hd.ne'
      field_simp; ring
    have hd_ne : G.d ≠ 0 := G.hd.ne'
    have hlhs1 : (2 / G.d) * (F.I * G.d * (1 / 2)) = F.I := by field_simp
    calc F.I + (16 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) * G.d ^ (-(2 : ℝ) / 3) *
          (∫ x in D.Ω, ((x 2) ^ (-(1 : ℝ) / 3) - G.d ^ (-(1 : ℝ) / 3)) * (x 2) ^ 2 *
            ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / y 2) x‖ ^ 2)
        = (2 / G.d) * (F.I * G.d * (1 / 2) +
            (8 / 9 : ℝ) * (P.ε₀ * Real.sqrt (2 * P.e / P.m)) *
              (G.d ^ ((1 : ℝ) / 3) *
                ∫ x in D.Ω, ((x 2) ^ (-(1 : ℝ) / 3) - G.d ^ (-(1 : ℝ) / 3)) * (x 2) ^ 2 *
                  ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / y 2) x‖ ^ 2)) := by
          rw [mul_add, hlhs1, ← mul_assoc, ← mul_assoc,
            show 2 / G.d * (8 / 9 * (P.ε₀ * Real.sqrt (2 * P.e / P.m))) * G.d ^ ((1 : ℝ) / 3) =
              2 / G.d * (8 / 9 * (P.ε₀ * Real.sqrt (2 * P.e / P.m)) * G.d ^ ((1 : ℝ) / 3)) by ring,
            hd_pow]
      _ ≤ I_CL P.ε₀ P.e P.m P.V G.d G.A := by rwa [hicl] at hmul
  -- Unconditional ceiling `I ≤ I_CL`
  have hdef_nonneg : 0 ≤ ∫ x in D.Ω, ((x 2) ^ (-(1 : ℝ) / 3) - G.d ^ (-(1 : ℝ) / 3)) * (x 2) ^ 2 *
      ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / y 2) x‖ ^ 2 := by
    refine setIntegral_nonneg D.isOpen_Ω.measurableSet fun x hx => ?_
    have hh_pos := H.h_pos x hx
    have hh_lt := H.h_lt_one x hx
    rw [G.h_eq_z x (subset_closure hx)] at hh_pos hh_lt
    have hx2_pos : 0 < x 2 := (div_pos_iff_of_pos_right G.hd).mp hh_pos
    have hx2_lt : x 2 < G.d := (div_lt_one G.hd).mp hh_lt
    have hw0 : 0 ≤ (x 2) ^ (-(1 : ℝ) / 3) - G.d ^ (-(1 : ℝ) / 3) := by
      have h1 : G.d ^ (-(1 : ℝ) / 3) ≤ (x 2) ^ (-(1 : ℝ) / 3) := by
        rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg G.hd.le,
          Real.rpow_neg hx2_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hx2_pos _)
          (Real.rpow_le_rpow hx2_pos.le hx2_lt.le (by norm_num))
      linarith
    positivity
  have hceil : F.I ≤ I_CL P.ε₀ P.e P.m P.V G.d G.A := by
    have hcoeff0 : 0 ≤ (16 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) * G.d ^ (-(2 : ℝ) / 3) := by
      have := P.hε₀; have := P.he; have := P.hm; have := G.hd; positivity
    linarith [mul_nonneg hcoeff0 hdef_nonneg]
  refine ⟨hdeficit, hceil, ?_⟩
  -- Rigidity when `I = I_CL`
  intro ⟨x₁, hx₁⟩ hI_eq_CL
  -- Step 4a: gradient deficit integral is 0, hence `grad3 (φ^(3/4)/h) = 0` a.e. on `D.Ω`
  have hdef_zero : ∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (H.h x) ^ 2 *
      ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / H.h y) x‖ ^ 2 = 0 := by
    have hge0 : 0 ≤ ∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (H.h x) ^ 2 *
        ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / H.h y) x‖ ^ 2 := by
      rw [hdef_int_eq]; exact mul_nonneg (Real.rpow_nonneg G.hd.le _) hdef_nonneg
    have hle0 : ∫ x in D.Ω, ((x 2) ^ (-(1 : ℝ) / 3) - G.d ^ (-(1 : ℝ) / 3)) * (x 2) ^ 2 *
        ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / y 2) x‖ ^ 2 ≤ 0 := by
      have hcoeff_pos : 0 < (16 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) * G.d ^ (-(2 : ℝ) / 3) := by
        have := P.hε₀; have := P.he; have := P.hm; have := G.hd; positivity
      rw [hI_eq_CL] at hdeficit
      nlinarith
    rw [hdef_int_eq]
    exact le_antisymm (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg G.hd.le _) hle0)
      (by rwa [← hdef_int_eq])
  have hφ_exact : ∀ x ∈ D.Ω, F.φ x = P.V * (x 2 / G.d) ^ ((4 : ℝ) / 3) :=
    planar_rigidity_phi_exact D P H G F hpot hInt2 hdef_zero hx₁
  have hcl_prod : ∀ x ∈ D.Ω,
      P.ε₀ * Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * laplacian3 F.φ x =
        J_CL P.ε₀ P.e P.m P.V G.d :=
    planar_cl_prod_eq D P H G F hφ_exact
  -- Deduce `‖J x‖ = J_CL` a.e. and `J x = J_CL • e3 2` a.e.
  have hJ_int_eq : ∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * ‖F.J x‖ =
      P.ε₀ * Real.sqrt (2 * P.e / P.m) *
        ∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * Real.sqrt (F.φ x) * laplacian3 F.φ x := by
    have h1 : F.I * G.d * (1 / 2) = (2 / 9 : ℝ) * (P.ε₀ * Real.sqrt (2 * P.e / P.m)) *
        P.V ^ ((3 : ℝ) / 2) * (G.A / G.d) := by
      rw [hI_eq_CL]; unfold I_CL J_CL
      have hd_ne : G.d ≠ 0 := G.hd.ne'
      field_simp; ring
    have h2 : P.ε₀ * Real.sqrt (2 * P.e / P.m) *
        ∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * Real.sqrt (F.φ x) * laplacian3 F.φ x ≤
        (2 / 9 : ℝ) * (P.ε₀ * Real.sqrt (2 * P.e / P.m)) * P.V ^ ((3 : ℝ) / 2) * (G.A / G.d) := by
      rw [hdef_zero, mul_zero, add_zero, G.Cvac_planar] at hmaster
      have hε₀_ne : P.ε₀ ≠ 0 := P.hε₀.ne'
      have hca : P.ε₀ * G.A / G.d / P.ε₀ = G.A / G.d := by field_simp
      rw [hca] at hmaster
      have hm := mul_le_mul_of_nonneg_left hmaster hconst_pos.le
      linarith
    linarith [hslice, hJ_int_le, h1, h2]
  have hae_normJ : ∀ᵐ x ∂(volume.restrict D.Ω), ‖F.J x‖ = J_CL P.ε₀ P.e P.m P.V G.d := by
    have hdiff_zero : ∫ x in D.Ω,
        (((H.h x) ^ (-(1 : ℝ) / 3) - 1) *
          (P.ε₀ * Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * laplacian3 F.φ x - ‖F.J x‖)) = 0 := by
      have heq : (fun x => ((H.h x) ^ (-(1 : ℝ) / 3) - 1) *
          (P.ε₀ * Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * laplacian3 F.φ x - ‖F.J x‖)) =
          fun x => P.ε₀ * Real.sqrt (2 * P.e / P.m) *
            (((H.h x) ^ (-(1 : ℝ) / 3) - 1) * Real.sqrt (F.φ x) * laplacian3 F.φ x) -
            ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * ‖F.J x‖ := by ext x; ring
      rw [heq, integral_sub (hInt1.const_mul _) hInt_wJ, integral_const_mul, hJ_int_eq, sub_self]
    have hInt_diff : IntegrableOn (fun x => ((H.h x) ^ (-(1 : ℝ) / 3) - 1) *
        (P.ε₀ * Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * laplacian3 F.φ x - ‖F.J x‖))
        D.Ω volume :=
      IntegrableOn.congr_fun ((hInt1.const_mul (P.ε₀ * Real.sqrt (2 * P.e / P.m))).sub hInt_wJ)
        (fun x _ => by dsimp only [Pi.sub_apply]; ring) D.isOpen_Ω.measurableSet
    have h0 := (integral_eq_zero_iff_of_nonneg_ae
      (by
        filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet] with x hx
        have h1 : (1 : ℝ) ≤ (H.h x) ^ (-(1 : ℝ) / 3) := by
          rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg (H.h_pos x hx).le]
          exact (one_le_inv₀ (Real.rpow_pos_of_pos (H.h_pos x hx) _)).mpr
            (Real.rpow_le_one (H.h_pos x hx).le (H.h_lt_one x hx).le (by norm_num))
        exact mul_nonneg (by linarith) (by linarith [hJ_bd x hx]))
      hInt_diff).mp hdiff_zero
    filter_upwards [h0, ae_restrict_mem D.isOpen_Ω.measurableSet] with x hx hmem
    have hw_pos : 0 < (H.h x) ^ (-(1 : ℝ) / 3) - 1 := by
      have h1 : (1 : ℝ) < (H.h x) ^ (-(1 : ℝ) / 3) := by
        rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg (H.h_pos x hmem).le]
        exact (one_lt_inv₀ (Real.rpow_pos_of_pos (H.h_pos x hmem) _)).mpr
          (Real.rpow_lt_one (H.h_pos x hmem).le (H.h_lt_one x hmem) (by norm_num))
      linarith
    have hsub0 := (mul_eq_zero.mp hx).resolve_left hw_pos.ne'
    linarith [hcl_prod x hmem]
  have hae_J_axial : ∀ᵐ x ∂(volume.restrict D.Ω), F.J x = ‖F.J x‖ • e3 2 := by
    have hslice_eq : F.I * G.d * (1 / 2) = ∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * ‖F.J x‖ := by
      have h1 : F.I * G.d * (1 / 2) = (2 / 9 : ℝ) * (P.ε₀ * Real.sqrt (2 * P.e / P.m)) *
          P.V ^ ((3 : ℝ) / 2) * (G.A / G.d) := by
        rw [hI_eq_CL]; unfold I_CL J_CL
        have hd_ne : G.d ≠ 0 := G.hd.ne'
        field_simp; ring
      have h2 : P.ε₀ * Real.sqrt (2 * P.e / P.m) *
          ∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * Real.sqrt (F.φ x) * laplacian3 F.φ x ≤
          (2 / 9 : ℝ) * (P.ε₀ * Real.sqrt (2 * P.e / P.m)) * P.V ^ ((3 : ℝ) / 2) * (G.A / G.d) := by
        rw [hdef_zero, mul_zero, add_zero, G.Cvac_planar] at hmaster
        have hε₀_ne : P.ε₀ ≠ 0 := P.hε₀.ne'
        have hca : P.ε₀ * G.A / G.d / P.ε₀ = G.A / G.d := by field_simp
        rw [hca] at hmaster
        have hm := mul_le_mul_of_nonneg_left hmaster hconst_pos.le
        linarith
      exact le_antisymm hslice (by rw [hJ_int_eq]; exact le_trans h2 h1.ge)
    exact planar_rigidity_J_axial D P H G C F hInt_wJ hint_w_half hslice_eq
  have hae_J_eq : ∀ᵐ x ∂(volume.restrict D.Ω), F.J x = J_CL P.ε₀ P.e P.m P.V G.d • e3 2 := by
    filter_upwards [hae_J_axial, hae_normJ] with x hx1 hx2
    rw [hx1, hx2]
  have hae_vel : ∀ᵐ x ∂(volume.restrict D.Ω), ∀ᵐ v ∂(F.f x),
      v = Real.sqrt (2 * P.e * F.φ x / P.m) • e3 2 :=
    planar_rigidity_ballistic D P H G F hcl_prod hae_J_eq
  exact ⟨hφ_exact, hae_J_eq, hae_vel⟩

end SpaceChargeLaw
