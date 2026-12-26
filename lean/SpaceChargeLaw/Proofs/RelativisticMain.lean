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
    (hM_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 < M t)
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
  refine intervalIntegral.integral_mono_ae_restrict zero_le_one (hInt_gM.const_mul I) hslice_int ?_
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [hflux, hslice_ae_int, hJ_slice_int, C.ae_grad_h_ne_zero_slice, hM_pos,
    ae_restrict_mem measurableSet_Ioo] with t ht_flux ht_q ht_J ht_gn ht_Mpos ht_oo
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
  have hcoeff : 0 ≤ g t / M t := div_nonneg (hg_nonneg t ht_oo) ht_Mpos.le
  calc I * (g t / M t) = (g t / M t) * I := by ring
    _ ≤ (g t / M t) * ∫ x, ‖J x‖ ∂(C.muSlice t) := mul_le_mul_of_nonneg_left ht_flux.2 hcoeff
    _ ≤ ∫ x, q x ∂(C.muSlice t) := h1

/-! ### Equipotential peak vacuum field `peakVacGrad`: measurability, integrability, and positivity -/

lemma peakVacGrad_nonneg (D : DiodeDomain) {ε₀ : ℝ} (H : VacuumPotential D ε₀) (t : ℝ) :
    0 ≤ peakVacGrad D H t :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ => hy ▸ norm_nonneg _

lemma exists_grad_h_upper_bound (D : DiodeDomain) {ε₀ : ℝ} (H : VacuumPotential D ε₀) :
    ∃ Gmax : ℝ, 0 < Gmax ∧ ∀ x ∈ closure D.Ω, ‖grad3 H.h x‖ ≤ Gmax := by
  rcases D.isCompact_closure_Ω.exists_bound_of_continuousOn H.contOn_grad_h with ⟨G₀, hG₀⟩
  exact ⟨max G₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun x hx => le_trans (hG₀ x hx) (le_max_left _ _)⟩

lemma bddAbove_peakVacGrad_set (D : DiodeDomain) {ε₀ : ℝ} (H : VacuumPotential D ε₀) (t : ℝ) :
    BddAbove ((fun x => ‖grad3 H.h x‖) '' {x ∈ D.Ω | H.h x = t}) := by
  rcases exists_grad_h_upper_bound D H with ⟨Gmax, _, hGmax⟩
  exact ⟨Gmax, fun _ ⟨x, hx, hy⟩ => hy ▸ hGmax x (subset_closure hx.1)⟩

lemma norm_grad3_le_peakVacGrad (D : DiodeDomain) {ε₀ : ℝ} (H : VacuumPotential D ε₀)
    {x : Point3} (hx : x ∈ D.Ω) :
    ‖grad3 H.h x‖ ≤ peakVacGrad D H (H.h x) :=
  le_csSup (bddAbove_peakVacGrad_set D H (H.h x)) ⟨x, ⟨hx, rfl⟩, rfl⟩

lemma peakVacGrad_le_of_bound (D : DiodeDomain) {ε₀ : ℝ} (H : VacuumPotential D ε₀)
    {Gmax : ℝ} (hGmax0 : 0 ≤ Gmax) (hGmax : ∀ x ∈ closure D.Ω, ‖grad3 H.h x‖ ≤ Gmax) (t : ℝ) :
    peakVacGrad D H t ≤ Gmax :=
  Real.sSup_le (fun _ ⟨x, hx, hy⟩ => hy ▸ hGmax x (subset_closure hx.1)) hGmax0

lemma measurable_peakVacGrad (D : DiodeDomain) {ε₀ : ℝ} (H : VacuumPotential D ε₀) :
    Measurable (peakVacGrad D H) := by
  refine measurable_of_Ioi fun c => ?_
  by_cases hc : c < 0
  · have hEq : peakVacGrad D H ⁻¹' Set.Ioi c = Set.univ := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
      exact lt_of_lt_of_le hc (peakVacGrad_nonneg D H t)
    rw [hEq]; exact MeasurableSet.univ
  · push Not at hc
    let U : Set Point3 := {x ∈ D.Ω | c < ‖grad3 H.h x‖}
    have hU_open : IsOpen U :=
      (H.contOn_grad_h.mono subset_closure).norm.isOpen_inter_preimage D.isOpen_Ω isOpen_Ioi
    have hpre : peakVacGrad D H ⁻¹' Set.Ioi c = H.h '' U := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_image, U, Set.mem_ofPred_eq]
      constructor
      · intro hlt
        set S : Set ℝ := (fun x => ‖grad3 H.h x‖) '' {x ∈ D.Ω | H.h x = t}
        have hne : S.Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          have : peakVacGrad D H t = 0 := by
            change sSup S = 0
            rw [hempty, Real.sSup_empty]
          linarith
        rcases (lt_csSup_iff (bddAbove_peakVacGrad_set D H t) hne).mp hlt with ⟨y, ⟨x, ⟨hxΩ, hht⟩, rfl⟩, hcy⟩
        exact ⟨x, ⟨hxΩ, hcy⟩, hht⟩
      · rintro ⟨x, ⟨hxΩ, hcx⟩, rfl⟩
        exact lt_of_lt_of_le hcx (norm_grad3_le_peakVacGrad D H hxΩ)
    rw [hpre]
    -- Cover open `U ⊆ ℝ³` by a countable family of closed balls with rational centers and radii
    let ratPt : (Fin 3 → ℚ) → Point3 := fun q =>
      (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i => (q i : ℝ))
    let Idx := {p : (Fin 3 → ℚ) × ℕ // Metric.closedBall (ratPt p.1) (1 / (p.2 + 1 : ℝ)) ⊆ U}
    have hU_eq : U = ⋃ p : Idx, Metric.closedBall (ratPt p.1.1) (1 / (p.1.2 + 1 : ℝ)) := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · intro hxU
        rcases Metric.isOpen_iff.mp hU_open x hxU with ⟨ε, hε, hball⟩
        rcases exists_nat_gt (2 / ε) with ⟨n, hn⟩
        have hn_pos : (0 : ℝ) < n + 1 := by positivity
        have hrad : 2 / (n + 1 : ℝ) < ε := by
          have h1 : 2 / ε < (n + 1 : ℝ) := lt_trans hn (by linarith)
          exact (div_lt_iff₀ hn_pos).mpr ((div_lt_iff₀ hε).mp h1 |> fun h => by linarith)
        have hdelta : (0 : ℝ) < 1 / (2 * (n + 1 : ℝ)) := by positivity
        have hex_q : ∀ i : Fin 3, ∃ q : ℚ, |(q : ℝ) - x i| < 1 / (2 * (n + 1 : ℝ)) := fun i => by
          rcases exists_rat_btwn (show x i - 1 / (2 * (n + 1 : ℝ)) < x i + 1 / (2 * (n + 1 : ℝ)) by linarith)
            with ⟨q, hq1, hq2⟩
          exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
        choose q hq using hex_q
        have hdist : dist x (ratPt q) < 1 / (n + 1 : ℝ) := by
          rw [EuclideanSpace.dist_eq]
          have hsum : ∑ i : Fin 3, dist (x i) (ratPt q i) ^ 2 < (1 / (n + 1 : ℝ)) ^ 2 := by
            have hterm : ∀ i : Fin 3, dist (x i) (ratPt q i) ^ 2 < (1 / (2 * (n + 1 : ℝ))) ^ 2 := by
              intro i
              have hdi : dist (x i) (ratPt q i) = |(q i : ℝ) - x i| := by
                rw [Real.dist_eq, abs_sub_comm]; simp [ratPt]
              rw [hdi]
              exact sq_lt_sq' (by linarith [abs_nonneg ((q i : ℝ) - x i), hq i]) (hq i)
            have h3 : ∑ i : Fin 3, dist (x i) (ratPt q i) ^ 2 <
                ∑ _i : Fin 3, (1 / (2 * (n + 1 : ℝ))) ^ 2 :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hterm i
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
            have hcmp : (3 : ℝ) * (1 / (2 * (n + 1 : ℝ))) ^ 2 < (1 / (n + 1 : ℝ)) ^ 2 := by
              have hsq : 0 < (1 / (n + 1 : ℝ)) ^ 2 := by positivity
              have : (3 : ℝ) * (1 / (2 * (n + 1 : ℝ))) ^ 2 = (3 / 4 : ℝ) * (1 / (n + 1 : ℝ)) ^ 2 := by
                field_simp [hn_pos.ne']; ring
              linarith
            exact lt_trans h3 hcmp
          calc Real.sqrt (∑ i : Fin 3, dist (x i) (ratPt q i) ^ 2)
              < Real.sqrt ((1 / (n + 1 : ℝ)) ^ 2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsum
            _ = 1 / (n + 1 : ℝ) := Real.sqrt_sq (by positivity)
        have hsub : Metric.closedBall (ratPt q) (1 / (n + 1 : ℝ)) ⊆ U := by
          intro y hy
          apply hball
          rw [Metric.mem_ball]
          have hy' : dist y (ratPt q) ≤ 1 / (n + 1 : ℝ) := Metric.mem_closedBall.mp hy
          have htri : dist y x ≤ dist y (ratPt q) + dist (ratPt q) x := dist_triangle y (ratPt q) x
          rw [dist_comm (ratPt q) x] at htri
          linarith [show (1 / (n + 1 : ℝ)) + (1 / (n + 1 : ℝ)) = 2 / (n + 1 : ℝ) by ring]
        exact ⟨⟨(q, n), hsub⟩, Metric.mem_closedBall.mpr hdist.le⟩
      · rintro ⟨p, hx_mem⟩
        exact p.2 hx_mem
    rw [hU_eq, Set.image_iUnion]
    refine MeasurableSet.iUnion fun p => ?_
    have hcomp : IsCompact (Metric.closedBall (ratPt p.1.1) (1 / (p.1.2 + 1 : ℝ))) :=
      isCompact_closedBall _ _
    have hsub_cl : Metric.closedBall (ratPt p.1.1) (1 / (p.1.2 + 1 : ℝ)) ⊆ closure D.Ω :=
      subset_trans p.2 (subset_trans (fun _ hy => hy.1) subset_closure)
    exact (hcomp.image_of_continuousOn (H.contOn_h.mono hsub_cl)).isClosed.measurableSet

lemma intervalIntegrable_wp_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    IntervalIntegrable (fun t => (wp p t) ^ 2) volume 0 1 := by
  unfold wp
  split_ifs with h13
  · -- `p = 1/3`: `(-log t)² = (log t)² ≤ 16 * t^(-1/2)` on `(0, 1]`
    have hdom : IntervalIntegrable (fun t : ℝ => (16 : ℝ) * t ^ (-(1 : ℝ) / 2)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 16
    have hmeas : AEStronglyMeasurable (fun t : ℝ => (-Real.log t) ^ 2)
        (volume.restrict (Set.uIoc 0 1)) :=
      (Real.measurable_log.neg.pow_const 2).aestronglyMeasurable
    rw [intervalIntegrable_iff] at hdom ⊢
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2
    rw [Real.norm_of_nonneg (sq_nonneg _), neg_sq]
    have hu_pos : 0 < t ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos ht0 _
    have hlog_eq : -Real.log t = 4 * Real.log (t ^ (-(1 : ℝ) / 4)) := by
      rw [Real.log_rpow ht0]; ring
    have hlog_nn : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht1)
    have hlog_le : -Real.log t ≤ 4 * t ^ (-(1 : ℝ) / 4) := by
      rw [hlog_eq]
      have := Real.log_le_sub_one_of_pos hu_pos
      linarith
    have hsq : (Real.log t) ^ 2 ≤ (4 * t ^ (-(1 : ℝ) / 4)) ^ 2 := by
      rw [← neg_sq]
      exact pow_le_pow_left₀ hlog_nn hlog_le 2
    have hpow2 : (4 * t ^ (-(1 : ℝ) / 4)) ^ 2 = 16 * t ^ (-(1 : ℝ) / 2) := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ (-(1 : ℝ) / 4)) 2, ← Real.rpow_mul ht0.le]; norm_num
    linarith
  · set α : ℝ := (3 * p - 1) / (p + 1) with hα_def
    have hp1' : 0 < p + 1 := by linarith
    have hα_le : α ≤ 1 / 3 := by
      rw [hα_def, div_le_iff₀ hp1']; linarith
    have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-2 * α)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h2 : IntervalIntegrable (fun t : ℝ => t ^ (-α)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hcomb : IntervalIntegrable (fun t : ℝ => (t ^ (-2 * α) - 2 * t ^ (-α) + 1) / α ^ 2)
        volume 0 1 :=
      ((h1.sub (h2.const_mul 2)).add intervalIntegrable_const).div_const (α ^ 2)
    refine hcomb.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hsq : (t ^ (-α)) ^ 2 = t ^ (-2 * α) := by
      rw [← Real.rpow_natCast (t ^ (-α)) 2, ← Real.rpow_mul ht.1.le]; congr 1; ring
    symm; rw [div_pow, sub_sq, hsq]; ring

/-- Key envelope theorem: for `p ∈ [0, 1/2]`, `peakVacGrad D H` is strictly positive a.e. on
`(0, 1)`, `wp p / peakVacGrad D H` is `IntervalIntegrable` on `[0, 1]`, and its integral on
`[0, 1]` is strictly positive (discharging all slice-envelope integrability/positivity hypotheses). -/
lemma peakVacGrad_wp_integrable_and_pos (D : DiodeDomain) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (H : VacuumPotential D ε₀) (C : CoareaSlicing D H) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    (∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 < peakVacGrad D H t) ∧
    IntervalIntegrable (fun t => wp p t / peakVacGrad D H t) volume 0 1 ∧
    0 < ∫ t in (0 : ℝ)..1, wp p t / peakVacGrad D H t := by
  have hflux_h := lem_1_equipotential_flux_general D H C (grad3 H.h) (H.Cvac / ε₀)
    (contDiffOn_grad3 D.isOpen_Ω H.contDiff_h) H.contOn_grad_h
    (fun x hx => by rw [div3_grad3]; exact H.harmonic_h x hx)
    H.h_ΓN H.int_grad_h_Γ₁
    (by rw [H.Cvac_eq]; field_simp [hε₀.ne'])
  have hInt_inv_prod : IntegrableOn (fun x => (‖grad3 H.h x‖)⁻¹ * ‖grad3 H.h x‖) D.Ω volume := by
    have h1 : IntegrableOn (fun _ : Point3 => (1 : ℝ)) D.Ω volume :=
      (continuousOn_const.integrableOn_compact D.isCompact_closure_Ω).mono_set subset_closure
    refine h1.congr_fun_ae ?_
    filter_upwards [C.ae_grad_h_ne_zero] with x hx
    exact (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)).symm
  have hInt_norm_prod : IntegrableOn (fun x => ‖grad3 H.h x‖ * ‖grad3 H.h x‖) D.Ω volume :=
    ((H.contOn_grad_h.norm.mul H.contOn_grad_h.norm).integrableOn_compact
      D.isCompact_closure_Ω).mono_set subset_closure
  have hnorm_slice_int := (C.coarea_integrable_slice (fun x => ‖grad3 H.h x‖) hInt_norm_prod).1
  have hinv_slice := C.coarea_integrable_slice (fun x => (‖grad3 H.h x‖)⁻¹) hInt_inv_prod
  have hCvac_div_pos : 0 < H.Cvac / ε₀ := div_pos H.Cvac_pos hε₀
  -- 1. Strict positivity a.e. on `(0, 1)` and pointwise AM-GM upper bound
  have hae_pos_and_bd : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      0 < peakVacGrad D H t ∧
      wp p t / peakVacGrad D H t ≤
        (Real.sqrt (ε₀ / H.Cvac) / 2) *
          ((wp p t) ^ 2 + ∫ x, (‖grad3 H.h x‖)⁻¹ ∂(C.muSlice t)) := by
    filter_upwards [hflux_h, hnorm_slice_int, hinv_slice.1, C.ae_grad_h_ne_zero_slice,
      ae_restrict_mem measurableSet_Ioo] with t ht_flux ht_norm ht_inv ht_gn ht_oo
    have hM_nn : 0 ≤ peakVacGrad D H t := peakVacGrad_nonneg D H t
    have hM_pos : 0 < peakVacGrad D H t := by
      by_contra hle
      push Not at hle
      have hM0 : peakVacGrad D H t = 0 := le_antisymm hle hM_nn
      have hae0 : ∀ᵐ x ∂(C.muSlice t), ‖grad3 H.h x‖ = 0 := by
        filter_upwards [C.supported_slice t ht_oo] with x hx
        have h1 := norm_grad3_le_peakVacGrad D H hx.1
        rw [hx.2, hM0] at h1
        exact le_antisymm h1 (norm_nonneg _)
      have hint0 : ∫ x, ‖grad3 H.h x‖ ∂(C.muSlice t) = 0 := by
        rw [integral_congr_ae hae0, integral_zero]
      linarith [ht_flux.2]
    refine ⟨hM_pos, ?_⟩
    -- On `Σ_t`, `‖∇h‖ ≤ M(t)² * ‖∇h‖⁻¹`, so `C_vac / ε₀ ≤ M(t)² * ∫_{Σ_t} ‖∇h‖⁻¹`
    have hpt_slice : ∀ᵐ x ∂(C.muSlice t),
        ‖grad3 H.h x‖ ≤ (peakVacGrad D H t) ^ 2 * (‖grad3 H.h x‖)⁻¹ := by
      filter_upwards [C.supported_slice t ht_oo, ht_gn] with x hx hgn
      have hpos : 0 < ‖grad3 H.h x‖ := norm_pos_iff.mpr hgn
      have hle : ‖grad3 H.h x‖ ≤ peakVacGrad D H t := by
        have := norm_grad3_le_peakVacGrad D H hx.1; rwa [hx.2] at this
      have hsq : ‖grad3 H.h x‖ ^ 2 ≤ (peakVacGrad D H t) ^ 2 :=
        pow_le_pow_left₀ hpos.le hle 2
      have hmul := mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hpos.le)
      have hcancel : ‖grad3 H.h x‖ ^ 2 * (‖grad3 H.h x‖)⁻¹ = ‖grad3 H.h x‖ := by
        field_simp [hpos.ne']
      rwa [hcancel] at hmul
    have hint_le : H.Cvac / ε₀ ≤
        (peakVacGrad D H t) ^ 2 * ∫ x, (‖grad3 H.h x‖)⁻¹ ∂(C.muSlice t) := by
      rw [← integral_const_mul]
      exact le_trans ht_flux.2 (integral_mono_ae ht_norm (ht_inv.const_mul _) hpt_slice)
    have hinv_int_nn : 0 ≤ ∫ x, (‖grad3 H.h x‖)⁻¹ ∂(C.muSlice t) :=
      integral_nonneg fun _ => inv_nonneg.mpr (norm_nonneg _)
    have hsq_inv : ((peakVacGrad D H t)⁻¹) ^ 2 ≤
        (ε₀ / H.Cvac) * ∫ x, (‖grad3 H.h x‖)⁻¹ ∂(C.muSlice t) := by
      have hM2 : 0 < (peakVacGrad D H t) ^ 2 := sq_pos_of_pos hM_pos
      have h1 : (H.Cvac / ε₀) / (peakVacGrad D H t) ^ 2 ≤
          ∫ x, (‖grad3 H.h x‖)⁻¹ ∂(C.muSlice t) :=
        (div_le_iff₀ hM2).mpr (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hε₀.le H.Cvac_pos.le)
      have hsimp : (ε₀ / H.Cvac) * ((H.Cvac / ε₀) / (peakVacGrad D H t) ^ 2) =
          ((peakVacGrad D H t)⁻¹) ^ 2 := by
        field_simp [hε₀.ne', H.Cvac_pos.ne', hM_pos.ne']
      rwa [hsimp] at h2
    have hinv_le : (peakVacGrad D H t)⁻¹ ≤
        Real.sqrt (ε₀ / H.Cvac) * Real.sqrt (∫ x, (‖grad3 H.h x‖)⁻¹ ∂(C.muSlice t)) := by
      rw [← Real.sqrt_mul (div_nonneg hε₀.le H.Cvac_pos.le)]
      calc (peakVacGrad D H t)⁻¹ = Real.sqrt (((peakVacGrad D H t)⁻¹) ^ 2) :=
            (Real.sqrt_sq (inv_nonneg.mpr hM_pos.le)).symm
        _ ≤ Real.sqrt ((ε₀ / H.Cvac) * ∫ x, (‖grad3 H.h x‖)⁻¹ ∂(C.muSlice t)) :=
            Real.sqrt_le_sqrt hsq_inv
    have hwp_nn : 0 ≤ wp p t := wp_nonneg hp0 (by linarith) ht_oo.1 ht_oo.2.le
    have hamgm : wp p t * Real.sqrt (∫ x, (‖grad3 H.h x‖)⁻¹ ∂(C.muSlice t)) ≤
        (1 / 2 : ℝ) * ((wp p t) ^ 2 + ∫ x, (‖grad3 H.h x‖)⁻¹ ∂(C.muSlice t)) := by
      have hsq_rt : (Real.sqrt (∫ x, (‖grad3 H.h x‖)⁻¹ ∂(C.muSlice t))) ^ 2 =
          ∫ x, (‖grad3 H.h x‖)⁻¹ ∂(C.muSlice t) := Real.sq_sqrt hinv_int_nn
      nlinarith [sq_nonneg (wp p t - Real.sqrt (∫ x, (‖grad3 H.h x‖)⁻¹ ∂(C.muSlice t))), hsq_rt]
    calc wp p t / peakVacGrad D H t
        = wp p t * (peakVacGrad D H t)⁻¹ := div_eq_mul_inv _ _
      _ ≤ wp p t * (Real.sqrt (ε₀ / H.Cvac) * Real.sqrt (∫ x, (‖grad3 H.h x‖)⁻¹ ∂(C.muSlice t))) :=
          mul_le_mul_of_nonneg_left hinv_le hwp_nn
      _ = Real.sqrt (ε₀ / H.Cvac) * (wp p t * Real.sqrt (∫ x, (‖grad3 H.h x‖)⁻¹ ∂(C.muSlice t))) := by
          ring
      _ ≤ Real.sqrt (ε₀ / H.Cvac) *
          ((1 / 2 : ℝ) * ((wp p t) ^ 2 + ∫ x, (‖grad3 H.h x‖)⁻¹ ∂(C.muSlice t))) :=
          mul_le_mul_of_nonneg_left hamgm (Real.sqrt_nonneg _)
      _ = (Real.sqrt (ε₀ / H.Cvac) / 2) *
          ((wp p t) ^ 2 + ∫ x, (‖grad3 H.h x‖)⁻¹ ∂(C.muSlice t)) := by ring
  have hae_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 < peakVacGrad D H t :=
    hae_pos_and_bd.mono fun _ h => h.1
  -- 2. `IntervalIntegrable (fun t => wp p t / peakVacGrad D H t) volume 0 1`
  have hInt_wpM : IntervalIntegrable (fun t => wp p t / peakVacGrad D H t) volume 0 1 := by
    have hdom : IntervalIntegrable (fun t =>
        (Real.sqrt (ε₀ / H.Cvac) / 2) *
          ((wp p t) ^ 2 + ∫ x, (‖grad3 H.h x‖)⁻¹ ∂(C.muSlice t))) volume 0 1 :=
      ((intervalIntegrable_wp_sq hp0 hp1).add hinv_slice.2).const_mul _
    have hmeas_wp : Measurable (wp p) := by
      unfold wp
      split_ifs
      · exact Real.measurable_log.neg
      · exact ((measurable_id.pow_const _).sub measurable_const).div_const _
    have hmeas : AEStronglyMeasurable (fun t => wp p t / peakVacGrad D H t)
        (volume.restrict (Set.uIoc 0 1)) :=
      (hmeas_wp.div (measurable_peakVacGrad D H)).aestronglyMeasurable
    rw [intervalIntegrable_iff] at hdom ⊢
    refine hdom.mono' hmeas ?_
    rw [Set.uIoc_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [hae_pos_and_bd, ae_restrict_mem measurableSet_Ioo] with t ht ht_oo
    have hnn : 0 ≤ wp p t / peakVacGrad D H t :=
      div_nonneg (wp_nonneg hp0 (by linarith) ht_oo.1 ht_oo.2.le) ht.1.le
    rw [Real.norm_of_nonneg hnn]
    exact ht.2
  -- 3. Strict positivity `0 < ∫ t in 0..1, wp p t / peakVacGrad D H t` via `peakVacGrad ≤ Gmax`
  have hden_pos : 0 < ∫ t in (0 : ℝ)..1, wp p t / peakVacGrad D H t := by
    rcases exists_grad_h_upper_bound D H with ⟨Gmax, hGmax_pos, hGmax⟩
    have hlb_int : IntervalIntegrable (fun t => wp p t / Gmax) volume 0 1 :=
      (intervalIntegrable_wp hp0 (by linarith)).div_const Gmax
    have hmono : ∫ t in (0 : ℝ)..1, wp p t / Gmax ≤
        ∫ t in (0 : ℝ)..1, wp p t / peakVacGrad D H t := by
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one hlb_int hInt_wpM ?_
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      filter_upwards [hae_pos, ae_restrict_mem measurableSet_Ioo] with t ht_pos ht_oo
      exact div_le_div_of_nonneg_left (wp_nonneg hp0 (by linarith) ht_oo.1 ht_oo.2.le) ht_pos
        (peakVacGrad_le_of_bound D H hGmax_pos.le hGmax t)
    have hlb_val : 0 < ∫ t in (0 : ℝ)..1, wp p t / Gmax := by
      rw [intervalIntegral.integral_div, integral_wp_eq hp0 (by linarith)]
      have : 0 < p + 1 := by linarith
      have : 0 < 1 - p := by linarith
      positivity
    linarith
  exact ⟨hae_pos, hInt_wpM, hden_pos⟩

/-- General-envelope version of Theorem 4(a) (library helper for arbitrary upper envelope `M`). -/
theorem thm_4a_relativistic_curved_of_envelope (D : DiodeDomain) (P : PhysicalParams) (c : ℝ)
    (H : VacuumPotential D P.ε₀) (C : CoareaSlicing D H) (F : RelKineticFlow D P c)
    (M : ℝ → ℝ)
    (hM_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 < M t)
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
    F.int_lap_φ F.int_grad_sq_φ hp0 (by linarith)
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

/-- Theorem 4(a) (`eq:thm4a`): Curved 3D relativistic space-charge ceiling for all `p ∈ [0, 1/2]`
with the paper's equipotential peak vacuum field `M(t) = peakVacGrad D H t`, proving denominator
integrability and strict positivity directly (zero envelope hypotheses). -/
theorem thm_4a_relativistic_curved (D : DiodeDomain) (P : PhysicalParams) (c : ℝ)
    (H : VacuumPotential D P.ε₀) (C : CoareaSlicing D H) (F : RelKineticFlow D P c)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    let ψV : ℝ := P.e * P.V / (P.m * c ^ 2)
    let M : ℝ → ℝ := peakVacGrad D H
    IntervalIntegrable (fun t => wp p t / M t) volume 0 1 ∧
    0 < (∫ t in (0 : ℝ)..1, wp p t / M t) ∧
    F.I ≤ P.ε₀ * c * (P.m * c ^ 2 / P.e) * (H.Cvac / P.ε₀) *
      (relCp p ψV * ψV ^ (p + 1) / ((p + 1) * ∫ t in (0 : ℝ)..1, wp p t / M t)) := by
  intro ψV M
  have ⟨hae_pos, hInt_wpM, hden_pos⟩ := peakVacGrad_wp_integrable_and_pos D P.hε₀ H C hp0 hp1
  have hM_bound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ᵐ x ∂(C.muSlice t), ‖grad3 H.h x‖ ≤ M t := fun t ht =>
    (C.supported_slice t ht).mono fun x hx => by
      have := norm_grad3_le_peakVacGrad D H hx.1; rwa [hx.2] at this
  exact ⟨hInt_wpM, hden_pos,
    thm_4a_relativistic_curved_of_envelope D P c H C F M hae_pos hM_bound hp0 hp1 hInt_wpM hden_pos⟩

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
    have hM_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 < M t :=
      Eventually.of_forall fun _ => by have := G.hd; positivity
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
    have h4a := thm_4a_relativistic_curved_of_envelope D P c H C F M hM_pos hM_bd hp0 hp1 hint_wpM hden_pos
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
