-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SpaceChargeLaw.Proofs.Kinetic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.L1
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Proposition 1: Master 3D ε-Regularized Sturm–Picone / Hardy–Child–Langmuir Identity

Proves:
- Exact integral `∫_0^1 w_p(t) dt = (p + 1) / (2 (1 - p))` for `p ∈ [0, 1)`.
- Pointwise identity `(p+1) (φ+δ)^p Δφ = Δ(U_δ^2) - (4p/(p+1)) ‖∇ U_δ‖^2`.
- Exact 3D Hardy–Sturm factorization `‖∇ U‖^2 = η^2 ‖∇(U/η)‖^2 + ⟨∇η, ∇(U^2/η)⟩`.
- Exact divergence identity for the combined Sturm–Picone vector field.
- Proposition 1(1): general power-law family `p ∈ [0, 1)` and `p = 1/2` special case.
- Proposition 1(2): general weighted Sturm–Picone pair `(W, η)` at `p = 1/2`.
-/

@[expose] public section

namespace SpaceChargeLaw

open MeasureTheory Filter Topology BigOperators

/-! ### 1. Properties and exact integral of `wp` and `wpEps` -/

lemma wp_nonneg {p t : ℝ} (hp0 : 0 ≤ p) (_hp1 : p < 1) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ wp p t := by
  unfold wp
  split_ifs with h13
  · exact neg_nonneg.mpr (Real.log_nonpos ht0.le ht1)
  · set α : ℝ := (3 * p - 1) / (p + 1) with hα_def
    have hp1' : 0 < p + 1 := by linarith
    have hα_ne : α ≠ 0 := by
      rw [hα_def, div_ne_zero_iff]
      refine ⟨?_, hp1'.ne'⟩
      intro h; apply h13; linarith
    rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
    · have hpow : t ^ (-α) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by linarith)
      exact div_nonneg_of_nonpos (by linarith) hα_neg.le
    · have hpow : 1 ≤ t ^ (-α) := by
        rw [Real.rpow_neg ht0.le]
        exact one_le_inv₀ (Real.rpow_pos_of_pos ht0 α) |>.mpr (Real.rpow_le_one ht0.le ht1 hα_pos.le)
      exact div_nonneg (by linarith) hα_pos.le

lemma differentiableAt_rpow_of_pos {f : Point3 → ℝ} {x : Point3} {q : ℝ}
    (hf : DifferentiableAt ℝ f x) (hpos : f x ≠ 0) :
    DifferentiableAt ℝ (fun y => (f y) ^ q) x := by
  have h1 : HasFDerivAt ((fun t : ℝ => t ^ q) ∘ f)
      ((q * (f x) ^ (q - 1)) • fderiv ℝ f x) x :=
    (Real.hasDerivAt_rpow_const (p := q) (Or.inl hpos)).comp_hasFDerivAt x hf.hasFDerivAt
  exact h1.differentiableAt

lemma differentiableAt_div_point3 {f g : Point3 → ℝ} {x : Point3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) :
    DifferentiableAt ℝ (fun y => f y / g y) x := by
  have hfun : (fun y => f y / g y) = fun y => f y * (g y)⁻¹ := by
    ext y; exact div_eq_mul_inv (f y) (g y)
  rw [hfun]
  exact hf.mul (hg.inv hg0)

lemma intervalIntegrable_wp {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    IntervalIntegrable (wp p) volume 0 1 := by
  unfold wp
  split_ifs with h13
  · exact IntervalIntegrable.neg intervalIntegral.intervalIntegrable_log'
  · set α : ℝ := (3 * p - 1) / (p + 1) with hα_def
    have hp1' : 0 < p + 1 := by linarith
    have hgt : (-1 : ℝ) < -α := by
      rw [hα_def]
      have : (3 * p - 1) / (p + 1) < 1 := by
        rw [div_lt_one hp1']; linarith
      linarith
    have hrpow : IntervalIntegrable (fun t : ℝ => t ^ (-α)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' hgt
    exact (hrpow.sub intervalIntegrable_const).div_const α

/-- Exact integral `∫_0^1 w_p(t) dt = (p + 1) / (2 (1 - p))` for every `p ∈ [0, 1)`. -/
theorem integral_wp_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (∫ t in (0 : ℝ)..1, wp p t) = (p + 1) / (2 * (1 - p)) := by
  unfold wp
  split_ifs with h13
  · subst h13
    rw [intervalIntegral.integral_neg, integral_log]
    norm_num
  · set α : ℝ := (3 * p - 1) / (p + 1) with hα_def
    have hp1' : 0 < p + 1 := by linarith
    have hα_ne : α ≠ 0 := by
      rw [hα_def, div_ne_zero_iff]
      exact ⟨fun h => h13 (by linarith), hp1'.ne'⟩
    have hgt : (-1 : ℝ) < -α := by
      rw [hα_def]
      have : (3 * p - 1) / (p + 1) < 1 := by rw [div_lt_one hp1']; linarith
      linarith
    have hrpow : IntervalIntegrable (fun t : ℝ => t ^ (-α)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' hgt
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hrpow intervalIntegrable_const,
      integral_rpow (Or.inl hgt), intervalIntegral.integral_const]
    have hpos_exp : 0 < -α + 1 := by linarith
    rw [Real.one_rpow, Real.zero_rpow hpos_exp.ne', sub_zero, smul_eq_mul, mul_one]
    have h1m : 1 - p ≠ 0 := by linarith
    have hden : -α + 1 = 2 * (1 - p) / (p + 1) := by
      rw [hα_def]; field_simp; ring
    rw [hden]
    have hα_eq : α = (3 * p - 1) / (p + 1) := hα_def
    rw [hα_eq]
    have h3p : 3 * p - 1 ≠ 0 := fun h => h13 (by linarith)
    have h3p'' : p * 3 - 1 ≠ 0 := fun h => h13 (by linarith)
    field_simp [h3p, h3p'', h1m, hp1'.ne']
    ring

lemma wpEps_one (p ε : ℝ) (hε : 0 < ε) : wpEps p ε 1 = 0 := by
  unfold wpEps
  split_ifs with h13
  · have h1 : 1 + ε ≠ 0 := by linarith
    rw [div_self h1, Real.log_one]
  · simp

lemma wpEps_nonneg {p ε t : ℝ} (hp0 : 0 ≤ p) (_hp1 : p < 1) (hε : 0 < ε)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ wpEps p ε t := by
  unfold wpEps
  have hte : 0 < t + ε := by linarith
  have h1e : 0 < 1 + ε := by linarith
  split_ifs with h13
  · exact Real.log_nonneg ((one_le_div hte).mpr (by linarith))
  · set α : ℝ := (3 * p - 1) / (p + 1) with hα_def
    have hp1' : 0 < p + 1 := by linarith
    have hα_ne : α ≠ 0 := by
      rw [hα_def, div_ne_zero_iff]
      exact ⟨fun h => h13 (by linarith), hp1'.ne'⟩
    rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
    · have hpow : (t + ε) ^ (-α) ≤ (1 + ε) ^ (-α) :=
        Real.rpow_le_rpow hte.le (by linarith) (by linarith)
      exact div_nonneg_of_nonpos (by linarith) hα_neg.le
    · have hpow : (1 + ε) ^ (-α) ≤ (t + ε) ^ (-α) := by
        rw [Real.rpow_neg h1e.le, Real.rpow_neg hte.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hte α)
          (Real.rpow_le_rpow hte.le (by linarith) hα_pos.le)
      exact div_nonneg (by linarith) hα_pos.le

lemma hasDerivAt_wpEps {p ε t : ℝ} (hp0 : 0 ≤ p) (hte : 0 < t + ε) (h1e : 0 < 1 + ε) :
    HasDerivAt (wpEps p ε) (-((t + ε) ^ (-((4 * p) / (p + 1))))) t := by
  unfold wpEps
  have hp1' : 0 < p + 1 := by linarith
  split_ifs with h13
  · subst h13
    have hfun : (fun s => Real.log ((1 + ε) / (s + ε))) =ᶠ[𝓝 t]
        fun s => Real.log (1 + ε) - Real.log (s + ε) := by
      filter_upwards [Ioi_mem_nhds hte |> fun hm =>
        (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds hm] with s hs
      exact Real.log_div h1e.ne' (ne_of_gt hs)
    have hd : HasDerivAt (fun s => Real.log (1 + ε) - Real.log (s + ε)) (-(t + ε)⁻¹) t := by
      have h1 : HasDerivAt (fun s : ℝ => s + ε) 1 t := by simpa using (hasDerivAt_id t).add_const ε
      have h2 : HasDerivAt (fun s : ℝ => Real.log (s + ε)) ((t + ε)⁻¹) t := by
        simpa [one_div] using h1.log hte.ne'
      have h3 := (hasDerivAt_const t (Real.log (1 + ε))).sub h2
      have h3' : HasDerivAt (fun s => Real.log (1 + ε) - Real.log (s + ε)) (0 - (t + ε)⁻¹) t := h3
      simpa using h3'
    have hexp : -((4 * (1 / 3 : ℝ)) / ((1 / 3 : ℝ) + 1)) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
    exact hd.congr_of_eventuallyEq hfun
  · set α : ℝ := (3 * p - 1) / (p + 1) with hα_def
    have hα_ne : α ≠ 0 := by
      rw [hα_def, div_ne_zero_iff]
      exact ⟨fun h => h13 (by linarith), hp1'.ne'⟩
    have h1 : HasDerivAt (fun s => s + ε) 1 t := by simpa using (hasDerivAt_id t).add_const ε
    have h2 : HasDerivAt (fun s => (s + ε) ^ (-α)) ((-α) * (t + ε) ^ (-α - 1)) t := by
      simpa using h1.rpow_const (p := -α) (Or.inl hte.ne')
    have h3 := (h2.sub_const ((1 + ε) ^ (-α))).div_const α
    have hexp : -α - 1 = -((4 * p) / (p + 1)) := by rw [hα_def]; field_simp; ring
    have hcoeff : (-α) * (t + ε) ^ (-α - 1) / α = -((t + ε) ^ (-((4 * p) / (p + 1)))) := by
      rw [hexp]; field_simp
    rwa [hcoeff] at h3

lemma hasDerivAt_wpEps_deriv {p ε t : ℝ} (_hp0 : 0 ≤ p) (hte : 0 < t + ε) :
    HasDerivAt (fun s => -((s + ε) ^ (-((4 * p) / (p + 1)))))
      ((4 * p / (p + 1)) * (t + ε) ^ (-((4 * p) / (p + 1)) - 1)) t := by
  have h1 : HasDerivAt (fun s : ℝ => s + ε) 1 t := by simpa using (hasDerivAt_id t).add_const ε
  have h2 : HasDerivAt (fun s : ℝ => (s + ε) ^ (-((4 * p) / (p + 1))))
      ((-((4 * p) / (p + 1))) * (t + ε) ^ (-((4 * p) / (p + 1)) - 1)) t := by
    have hr := h1.rpow_const (p := -((4 * p) / (p + 1))) (Or.inl hte.ne')
    simpa [mul_one] using hr
  have h3 : HasDerivAt (fun s => -((s + ε) ^ (-((4 * p) / (p + 1)))))
      (-((-((4 * p) / (p + 1))) * (t + ε) ^ (-((4 * p) / (p + 1)) - 1))) t := h2.neg
  simpa using h3

lemma contDiffOn_wpEps {p ε : ℝ} (hp0 : 0 ≤ p) (hε : 0 < ε) :
    ContDiffOn ℝ 2 (wpEps p ε) (Set.Ioi (-ε)) := by
  have hopen : IsOpen (Set.Ioi (-ε)) := isOpen_Ioi
  have h1e : 0 < 1 + ε := by linarith
  have hderiv : ∀ t ∈ Set.Ioi (-ε),
      HasDerivAt (wpEps p ε) (-((t + ε) ^ (-((4 * p) / (p + 1))))) t := fun t ht =>
    hasDerivAt_wpEps hp0 (by linarith [Set.mem_Ioi.mp ht]) h1e
  have hcd1 : ContDiffOn ℝ 1 (fun t : ℝ => -((t + ε) ^ (-((4 * p) / (p + 1))))) (Set.Ioi (-ε)) := by
    have hadd : ContDiffOn ℝ 1 (fun t : ℝ => t + ε) (Set.Ioi (-ε)) :=
      (contDiffOn_id : ContDiffOn ℝ 1 (fun t : ℝ => t) (Set.Ioi (-ε))).add
        (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => ε) (Set.Ioi (-ε)))
    exact (hadd.rpow_const_of_ne (fun t ht => by linarith [Set.mem_Ioi.mp ht])).neg
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl]
  refine (contDiffOn_succ_iff_deriv_of_isOpen hopen).mpr ⟨?_, fun h => by simp at h, ?_⟩
  · intro t ht
    exact (hderiv t ht).differentiableAt.differentiableWithinAt
  · refine hcd1.congr fun t ht => ?_
    exact (hderiv t ht).deriv

lemma tendsto_wpEps {p t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε : ℝ => wpEps p ε t) (𝓝[>] 0) (𝓝 (wp p t)) := by
  unfold wpEps wp
  split_ifs with h13
  · have h1 : Tendsto (fun ε : ℝ => (1 + ε) / (t + ε)) (𝓝[>] 0) (𝓝 ((1 + 0) / (t + 0))) := by
      have hc : ContinuousAt (fun ε : ℝ => (1 + ε) / (t + ε)) 0 :=
        (continuousAt_const.add continuousAt_id).div (continuousAt_const.add continuousAt_id)
          (by change t + 0 ≠ 0; linarith)
      exact hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simp only [add_zero] at h1
    have h2 : Tendsto (fun ε : ℝ => Real.log ((1 + ε) / (t + ε))) (𝓝[>] 0) (𝓝 (Real.log (1 / t))) :=
      (Real.continuousAt_log (by positivity)).tendsto.comp h1
    simpa [one_div, Real.log_inv] using h2
  · set α : ℝ := (3 * p - 1) / (p + 1)
    have ht_add : ContinuousAt (fun ε : ℝ => (t + ε) ^ (-α)) 0 :=
      (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by change t + 0 ≠ 0; linarith))
    have h1_add : ContinuousAt (fun ε : ℝ => (1 + ε) ^ (-α)) 0 :=
      (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by change (1 : ℝ) + 0 ≠ 0; norm_num))
    have hcomb := ((ht_add.sub h1_add).div_const α).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [add_zero, Real.one_rpow] using hcomb

/-! ### 2. Exact 5-line pointwise identity and 3D Hardy–Sturm factorization -/

/-- Exact 3D pointwise identity (`eq:ptwise-p`) for `U_δ = (φ + δ)^((p+1)/2)`:
`(p+1)(φ+δ)^p Δφ = Δ((φ+δ)^(p+1)) - (4p/(p+1)) ‖∇((φ+δ)^((p+1)/2))‖^2`. -/
theorem ptwise_power_identity {Ω : Set Point3} (hΩ : IsOpen Ω) {φ : Point3 → ℝ}
    (hφ : ContDiffOn ℝ 2 φ Ω) {p δ : ℝ} (hp : 0 ≤ p) (hδ : 0 < δ)
    {x : Point3} (hx : x ∈ Ω) (hφ_nonneg : ∀ y ∈ Ω, 0 ≤ φ y) :
    (p + 1) * (φ x + δ) ^ p * laplacian3 φ x =
      laplacian3 (fun y => (φ y + δ) ^ (p + 1)) x -
        (4 * p / (p + 1)) * ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2)) x‖ ^ 2 := by
  have hp1 : 0 < p + 1 := by linarith
  have hpos : ∀ y ∈ Ω, 0 < φ y + δ := fun y hy => by linarith [hφ_nonneg y hy]
  have hd_u : ∀ y ∈ Ω, HasDerivAt (fun t : ℝ => t ^ ((p + 1) / 2))
      (((p + 1) / 2) * (φ y + δ) ^ ((p + 1) / 2 - 1)) (φ y + δ) := fun y hy =>
    Real.hasDerivAt_rpow_const (Or.inl (hpos y hy).ne')
  have hd_u2 : ∀ y ∈ Ω, HasDerivAt (fun t : ℝ => t ^ (p + 1))
      ((p + 1) * (φ y + δ) ^ p) (φ y + δ) := fun y hy => by
    have h := Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl (hpos y hy).ne')
    simpa [add_sub_cancel_right] using h
  have hgrad_u :
      grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2)) x =
        (((p + 1) / 2) * (φ x + δ) ^ ((p - 1) / 2)) • grad3 φ x := by
    have hdiff : DifferentiableAt ℝ (fun y => φ y + δ) x :=
      (differentiableAt_of_contDiffOn hΩ (by decide) hφ hx).add (differentiableAt_const δ)
    have hcomp := grad3_comp_real (hd_u x hx) hdiff
    rw [grad3_add_const φ δ (differentiableAt_of_contDiffOn hΩ (by decide) hφ hx)] at hcomp
    have hexp : (p + 1) / 2 - 1 = (p - 1) / 2 := by ring
    rwa [hexp] at hcomp
  have hnorm_u :
      ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2)) x‖ ^ 2 =
        ((p + 1) / 2) ^ 2 * (φ x + δ) ^ (p - 1) * ‖grad3 φ x‖ ^ 2 := by
    rw [hgrad_u, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow]
    have hpow2 : ((φ x + δ) ^ ((p - 1) / 2)) ^ 2 = (φ x + δ) ^ (p - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos x hx).le]
      congr 1; norm_num
    rw [hpow2]
  have hlap_u2 :
      laplacian3 (fun y => (φ y + δ) ^ (p + 1)) x =
        (p + 1) * (φ x + δ) ^ p * laplacian3 φ x +
          (p + 1) * p * (φ x + δ) ^ (p - 1) * ‖grad3 φ x‖ ^ 2 := by
    unfold laplacian3
    rw [norm_sq_grad3_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have heq : partial3 i (fun y => (φ y + δ) ^ (p + 1)) =ᶠ[𝓝 x]
        fun y => ((p + 1) * (φ y + δ) ^ p) * partial3 i φ y := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      have hdiff : DifferentiableAt ℝ (fun z => φ z + δ) y :=
        (differentiableAt_of_contDiffOn hΩ (by decide) hφ hy).add (differentiableAt_const δ)
      rw [partial3_comp_real i (hd_u2 y hy) hdiff,
        partial3_add_const i φ δ (differentiableAt_of_contDiffOn hΩ (by decide) hφ hy)]
    have hdiff_φ : DifferentiableAt ℝ (fun y => φ y + δ) x :=
      (differentiableAt_of_contDiffOn hΩ (by decide) hφ hx).add (differentiableAt_const δ)
    have hdiff_pow : DifferentiableAt ℝ (fun y => (p + 1) * (φ y + δ) ^ p) x :=
      (differentiableAt_rpow_of_pos hdiff_φ (hpos x hx).ne').const_mul (p + 1)
    have hdiff_pi : DifferentiableAt ℝ (partial3 i φ) x :=
      differentiableAt_of_contDiffOn hΩ (by decide) (contDiffOn_partial3 hΩ hφ i) hx
    rw [partial3_congr_nhds i heq, partial3_mul i _ _ hdiff_pow hdiff_pi]
    have hp_pow : partial3 i (fun y => (p + 1) * (φ y + δ) ^ p) x =
        (p + 1) * (p * (φ x + δ) ^ (p - 1) * partial3 i φ x) := by
      rw [partial3_const_mul i (p + 1) (fun y => (φ y + δ) ^ p)
        (differentiableAt_rpow_of_pos hdiff_φ (hpos x hx).ne'),
        partial3_comp_real i (Real.hasDerivAt_rpow_const (p := p) (Or.inl (hpos x hx).ne')) hdiff_φ,
        partial3_add_const i φ δ (differentiableAt_of_contDiffOn hΩ (by decide) hφ hx)]
    rw [hp_pow]
    ring
  rw [hlap_u2, hnorm_u]
  have hp1_ne : p + 1 ≠ 0 := hp1.ne'
  field_simp
  ring

/-- Exact 3D Hardy–Sturm factorization: for differentiable `U, η` at `x` with `η x ≠ 0`,
`‖∇ U‖^2 = η^2 ‖∇(U/η)‖^2 + ⟨∇η, ∇(U^2/η)⟩`. -/
theorem hardy_sturm_factorization {U η : Point3 → ℝ} {x : Point3}
    (hU : DifferentiableAt ℝ U x) (hη : DifferentiableAt ℝ η x) (hη0 : η x ≠ 0) :
    ‖grad3 U x‖ ^ 2 =
      (η x) ^ 2 * ‖grad3 (fun y => U y / η y) x‖ ^ 2 +
        inner ℝ (grad3 η x) (grad3 (fun y => (U y) ^ 2 / η y) x) := by
  rw [norm_sq_grad3_eq_sum, norm_sq_grad3_eq_sum, inner_grad3_eq_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hU2 : DifferentiableAt ℝ (fun y => (U y) ^ 2) x := hU.pow 2
  have hpU2 : partial3 i (fun y => (U y) ^ 2) x = 2 * U x * partial3 i U x := by
    have hmul : (fun y => (U y) ^ 2) = fun y => U y * U y := by ext y; ring
    rw [hmul, partial3_mul i U U hU hU]
    ring
  rw [partial3_div i U η hU hη hη0, partial3_div i (fun y => (U y) ^ 2) η hU2 hη hη0, hpU2]
  field_simp
  ring

/-- Exact combined divergence identity uniting Steps 1, 3, 4, and 5 of Proposition 1. -/
theorem div3_master_field {Ω : Set Point3} (hΩ : IsOpen Ω)
    {φ W η : Point3 → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) (hW : ContDiffOn ℝ 2 W Ω)
    (hη : ContDiffOn ℝ 2 η Ω) {p δ : ℝ} (hp : 0 ≤ p) (hδ : 0 < δ)
    (hφ_nonneg : ∀ y ∈ Ω, 0 ≤ φ y) (hη_pos : ∀ y ∈ Ω, 0 < η y)
    {x : Point3} (hx : x ∈ Ω) :
    let c : ℝ := 4 * p / (p + 1)
    let F : Point3 → Point3 := fun y =>
      (W y * ((p + 1) * (φ y + δ) ^ p)) • grad3 φ y -
      ((φ y + δ) ^ (p + 1)) • grad3 W y -
      (c * W y * (φ y + δ) ^ (p + 1) / η y) • grad3 η y
    div3 F x =
      W x * ((p + 1) * (φ x + δ) ^ p * laplacian3 φ x +
        c * (η x) ^ 2 * ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2) -
      (φ x + δ) ^ (p + 1) *
        (laplacian3 W x + c * (inner ℝ (grad3 W x) (grad3 η x) / η x) +
          c * W x * (laplacian3 η x / η x)) := by
  intro c F
  have hpos : ∀ y ∈ Ω, 0 < φ y + δ := fun y hy => by linarith [hφ_nonneg y hy]
  have hdφ := differentiableAt_of_contDiffOn hΩ (by decide) hφ hx
  have hdW := differentiableAt_of_contDiffOn hΩ (by decide) hW hx
  have hdη := differentiableAt_of_contDiffOn hΩ (by decide) hη hx
  have hdgφ := differentiableAt_of_contDiffOn hΩ (by decide) (contDiffOn_grad3 hΩ hφ) hx
  have hdgW := differentiableAt_of_contDiffOn hΩ (by decide) (contDiffOn_grad3 hΩ hW) hx
  have hdgη := differentiableAt_of_contDiffOn hΩ (by decide) (contDiffOn_grad3 hΩ hη) hx
  have hd_φδ : DifferentiableAt ℝ (fun y => φ y + δ) x := hdφ.add (differentiableAt_const δ)
  have hd_u2 : DifferentiableAt ℝ (fun y => (φ y + δ) ^ (p + 1)) x :=
    differentiableAt_rpow_of_pos hd_φδ (hpos x hx).ne'
  have hd_u : DifferentiableAt ℝ (fun y => (φ y + δ) ^ ((p + 1) / 2)) x :=
    differentiableAt_rpow_of_pos hd_φδ (hpos x hx).ne'
  have hU2_eq : ∀ y ∈ Ω, ((φ y + δ) ^ ((p + 1) / 2)) ^ 2 = (φ y + δ) ^ (p + 1) := fun y hy => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos y hy).le]
    congr 1; norm_num
  have hcd_u2 : ContDiffOn ℝ 2 (fun y => (φ y + δ) ^ (p + 1)) Ω :=
    (hφ.add contDiffOn_const).rpow_const_of_ne (fun y hy => (hpos y hy).ne')
  have hgrad_u2_eq : ∀ y ∈ Ω,
      grad3 (fun z => (φ z + δ) ^ (p + 1)) y = ((p + 1) * (φ y + δ) ^ p) • grad3 φ y := by
    intro y hy
    have hdφy := differentiableAt_of_contDiffOn hΩ (by decide) hφ hy
    have hdφyδ : DifferentiableAt ℝ (fun z => φ z + δ) y := hdφy.add (differentiableAt_const δ)
    have hd1 : HasDerivAt (fun t : ℝ => t ^ (p + 1)) ((p + 1) * (φ y + δ) ^ p) (φ y + δ) := by
      simpa [add_sub_cancel_right] using
        Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl (hpos y hy).ne')
    rw [grad3_comp_real hd1 hdφyδ, grad3_add_const φ δ hdφy]
  have hF1_eq : (fun y => (W y * ((p + 1) * (φ y + δ) ^ p)) • grad3 φ y) =ᶠ[𝓝 x]
      fun y => W y • grad3 (fun z => (φ z + δ) ^ (p + 1)) y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    rw [hgrad_u2_eq y hy, mul_smul]
  have hdiv_F1 :
      div3 (fun y => (W y * ((p + 1) * (φ y + δ) ^ p)) • grad3 φ y) x =
        inner ℝ (grad3 W x) (grad3 (fun z => (φ z + δ) ^ (p + 1)) x) +
          W x * laplacian3 (fun z => (φ z + δ) ^ (p + 1)) x := by
    have hcongr : div3 (fun y => (W y * ((p + 1) * (φ y + δ) ^ p)) • grad3 φ y) x =
        div3 (fun y => W y • grad3 (fun z => (φ z + δ) ^ (p + 1)) y) x := by
      unfold div3
      refine Finset.sum_congr rfl fun i _ => partial3_congr_nhds i ?_
      filter_upwards [hF1_eq] with y hy
      exact congrArg (fun v : Point3 => v i) hy
    rw [hcongr, div3_smul hdW (differentiableAt_of_contDiffOn hΩ (by decide)
      (contDiffOn_grad3 hΩ hcd_u2) hx), div3_grad3]
  have hdiv_F2 :
      div3 (fun y => ((φ y + δ) ^ (p + 1)) • grad3 W y) x =
        inner ℝ (grad3 (fun z => (φ z + δ) ^ (p + 1)) x) (grad3 W x) +
          (φ x + δ) ^ (p + 1) * laplacian3 W x := by
    rw [div3_smul hd_u2 hdgW, div3_grad3]
  have hdiv_F3 :
      div3 (fun y => (c * W y * (φ y + δ) ^ (p + 1) / η y) • grad3 η y) x =
        c * W x * inner ℝ (grad3 (fun z => (φ z + δ) ^ (p + 1) / η z) x) (grad3 η x) +
        c * (φ x + δ) ^ (p + 1) * (inner ℝ (grad3 W x) (grad3 η x) / η x) +
        c * W x * (φ x + δ) ^ (p + 1) * (laplacian3 η x / η x) := by
    have hrewrite : (fun y => (c * W y * (φ y + δ) ^ (p + 1) / η y) • grad3 η y) =
        fun y => ((c * W y) * ((φ y + δ) ^ (p + 1) / η y)) • grad3 η y := by
      funext y; congr 1; ring
    have hd_q : DifferentiableAt ℝ (fun y => (φ y + δ) ^ (p + 1) / η y) x :=
      differentiableAt_div_point3 hd_u2 hdη (hη_pos x hx).ne'
    have hd_cW : DifferentiableAt ℝ (fun y => c * W y) x := hdW.const_mul c
    have hdiv3 := div3_smul (g := fun y => (c * W y) * ((φ y + δ) ^ (p + 1) / η y))
      (hd_cW.mul hd_q) hdgη
    rw [hrewrite, hdiv3, div3_grad3]
    have hgrad_prod :
        grad3 (fun y => (c * W y) * ((φ y + δ) ^ (p + 1) / η y)) x =
          ((φ x + δ) ^ (p + 1) / η x) • (c • grad3 W x) +
            (c * W x) • grad3 (fun y => (φ y + δ) ^ (p + 1) / η y) x := by
      ext i
      simp only [grad3_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [partial3_mul i _ _ hd_cW hd_q, partial3_const_mul i c W hdW]
      ring
    rw [hgrad_prod, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    ring
  have hd_F1 : DifferentiableAt ℝ (fun y => (W y * ((p + 1) * (φ y + δ) ^ p)) • grad3 φ y) x := by
    have hd_p : DifferentiableAt ℝ (fun y => (φ y + δ) ^ p) x :=
      differentiableAt_rpow_of_pos hd_φδ (hpos x hx).ne'
    exact (hdW.mul (hd_p.const_mul (p + 1))).smul hdgφ
  have hd_F2 : DifferentiableAt ℝ (fun y => ((φ y + δ) ^ (p + 1)) • grad3 W y) x :=
    hd_u2.smul hdgW
  have hd_F3 : DifferentiableAt ℝ (fun y => (c * W y * (φ y + δ) ^ (p + 1) / η y) • grad3 η y) x :=
    (differentiableAt_div_point3 ((hdW.const_mul c).mul hd_u2) hdη (hη_pos x hx).ne').smul hdgη
  have hdiv_all : div3 F x =
      div3 (fun y => (W y * ((p + 1) * (φ y + δ) ^ p)) • grad3 φ y) x -
      div3 (fun y => ((φ y + δ) ^ (p + 1)) • grad3 W y) x -
      div3 (fun y => (c * W y * (φ y + δ) ^ (p + 1) / η y) • grad3 η y) x := by
    dsimp only [F]
    have h1 := div3_sub
      (F := fun y => (W y * ((p + 1) * (φ y + δ) ^ p)) • grad3 φ y - (φ y + δ) ^ (p + 1) • grad3 W y)
      (G := fun y => (c * W y * (φ y + δ) ^ (p + 1) / η y) • grad3 η y) (hd_F1.sub hd_F2) hd_F3
    have h2 := div3_sub
      (F := fun y => (W y * ((p + 1) * (φ y + δ) ^ p)) • grad3 φ y)
      (G := fun y => (φ y + δ) ^ (p + 1) • grad3 W y) hd_F1 hd_F2
    exact h1.trans (by rw [h2])
  have hpt := ptwise_power_identity hΩ hφ hp hδ hx hφ_nonneg
  have hhardy := hardy_sturm_factorization hd_u hdη (hη_pos x hx).ne'
  have hgrad_q_eq :
      grad3 (fun y => ((φ y + δ) ^ ((p + 1) / 2)) ^ 2 / η y) x =
        grad3 (fun y => (φ y + δ) ^ (p + 1) / η y) x := by
    ext i
    exact partial3_congr_nhds i (by filter_upwards [hΩ.mem_nhds hx] with y hy; rw [hU2_eq y hy])
  rw [hgrad_q_eq] at hhardy
  have hcomm1 : inner ℝ (grad3 W x) (grad3 (fun z => (φ z + δ) ^ (p + 1)) x) =
      inner ℝ (grad3 (fun z => (φ z + δ) ^ (p + 1)) x) (grad3 W x) := real_inner_comm _ _
  have hcomm2 : inner ℝ (grad3 (fun z => (φ z + δ) ^ (p + 1) / η z) x) (grad3 η x) =
      inner ℝ (grad3 η x) (grad3 (fun z => (φ z + δ) ^ (p + 1) / η z) x) := real_inner_comm _ _
  rw [hdiv_all, hdiv_F1, hdiv_F2, hdiv_F3, hcomm1, hcomm2]
  -- Combine `hpt` and `hhardy` cleanly by linear algebra!
  dsimp only [c] at *
  linarith [show W x * (laplacian3 (fun z => (φ z + δ) ^ (p + 1)) x -
      (4 * p / (p + 1)) * inner ℝ (grad3 η x) (grad3 (fun z => (φ z + δ) ^ (p + 1) / η z) x)) =
      W x * ((p + 1) * (φ x + δ) ^ p * laplacian3 φ x +
        (4 * p / (p + 1)) * (η x) ^ 2 * ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2) by
    have h1 : laplacian3 (fun z => (φ z + δ) ^ (p + 1)) x =
        (p + 1) * (φ x + δ) ^ p * laplacian3 φ x +
          (4 * p / (p + 1)) * ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2)) x‖ ^ 2 := by linarith
    rw [h1, hhardy]; ring]

/-! ### 3. Pointwise convergence of `grad3 ((φ + δ)^((p+1)/2) / η)` as `δ ↓ 0` -/

/-- If `φ ≥ 0` is `C²` on open `Ω` and `φ x = 0`, then `grad3 φ x = 0` and for `p > 0`,
`HasFDerivAt (fun y => (φ y)^((p+1)/2)) 0 x`. -/
lemma hasFDerivAt_rpow_zero_of_isLocalMin {Ω : Set Point3} (hΩ : IsOpen Ω)
    {φ : Point3 → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) (hφ_nonneg : ∀ y ∈ Ω, 0 ≤ φ y)
    {p : ℝ} (hp : 0 < p) {x : Point3} (hx : x ∈ Ω) (hφx : φ x = 0) :
    fderiv ℝ φ x = 0 ∧ HasFDerivAt (fun y => (φ y) ^ ((p + 1) / 2)) (0 : Point3 →L[ℝ] ℝ) x := by
  have hmin : IsLocalMin φ x := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    rw [hφx]; exact hφ_nonneg y hy
  have hfderiv0 : fderiv ℝ φ x = 0 := hmin.fderiv_eq_zero
  refine ⟨hfderiv0, ?_⟩
  -- Since `φ` is `C²` on open `Ω`, `fderiv ℝ φ` is differentiable at `x`, so `‖fderiv ℝ φ y‖ = O(‖y - x‖)`.
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ φ) Ω := by
    have h2 : ContDiffOn ℝ 1 (fderivWithin ℝ φ Ω) Ω :=
      hφ.fderivWithin hΩ.uniqueDiffOn (by decide)
    exact h2.congr fun y hy => (fderivWithin_of_isOpen hΩ hy).symm
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    differentiableAt_of_contDiffOn hΩ (by decide) hfd_cd hx
  have hO : (fun y => fderiv ℝ φ y - fderiv ℝ φ x) =O[𝓝 x] (fun y => y - x) :=
    hfd_diff.hasFDerivAt.isBigO_sub
  rcases hO.bound with ⟨C, hC⟩
  set M : ℝ := max C 1 with hM_def
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hmem : {y | ‖fderiv ℝ φ y - fderiv ℝ φ x‖ ≤ C * ‖y - x‖} ∩ Ω ∈ 𝓝 x :=
    Filter.inter_mem hC (hΩ.mem_nhds hx)
  rcases Metric.mem_nhds_iff.mp hmem with ⟨r, hr_pos, hr_sub⟩
  have hquad : ∀ y ∈ Metric.ball x r, φ y ≤ M * ‖y - x‖ ^ 2 := by
    intro y hy
    by_cases hyx : y = x
    · subst hyx; simp [hφx]
    · have hnorm_pos : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hyx
      have hball_sub : Metric.ball x r ⊆ Ω := fun z hz => (hr_sub hz).2
      have hseg_sub : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ Metric.ball x r := by
        intro t ht
        rw [Metric.mem_ball, dist_eq_norm]
        have h1 : x + t • (y - x) - x = t • (y - x) := by abel
        rw [h1, norm_smul, Real.norm_of_nonneg ht.1]
        have hy_lt : ‖y - x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        calc t * ‖y - x‖ ≤ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right ht.2 hnorm_pos.le
          _ = ‖y - x‖ := one_mul _
          _ < r := hy_lt
      let γ : ℝ → ℝ := fun t => φ (x + t • (y - x))
      have hγ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt γ (fderiv ℝ φ (x + t • (y - x)) (y - x)) t := by
        intro t ht
        have hdφ : DifferentiableAt ℝ φ (x + t • (y - x)) :=
          differentiableAt_of_contDiffOn hΩ (by decide) hφ (hball_sub (hseg_sub t ht))
        have hdline : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
          simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
        exact hdφ.hasFDerivAt.comp_hasDerivAt t hdline
      have hγ_bound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖deriv γ t‖ ≤ M * ‖y - x‖ ^ 2 := by
        intro t ht
        rw [(hγ_deriv t ⟨ht.1, ht.2.le⟩).deriv]
        have hzb := hseg_sub t ⟨ht.1, ht.2.le⟩
        have h1 : ‖fderiv ℝ φ (x + t • (y - x)) - fderiv ℝ φ x‖ ≤ C * ‖x + t • (y - x) - x‖ :=
          (hr_sub hzb).1
        rw [hfderiv0, sub_zero] at h1
        have hnorm_t : ‖x + t • (y - x) - x‖ ≤ ‖y - x‖ := by
          have : x + t • (y - x) - x = t • (y - x) := by abel
          rw [this, norm_smul, Real.norm_of_nonneg ht.1]
          exact mul_le_of_le_one_left hnorm_pos.le ht.2.le
        calc ‖fderiv ℝ φ (x + t • (y - x)) (y - x)‖
            ≤ ‖fderiv ℝ φ (x + t • (y - x))‖ * ‖y - x‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (C * ‖x + t • (y - x) - x‖) * ‖y - x‖ :=
              mul_le_mul_of_nonneg_right h1 hnorm_pos.le
          _ ≤ (M * ‖x + t • (y - x) - x‖) * ‖y - x‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _)) hnorm_pos.le
          _ ≤ (M * ‖y - x‖) * ‖y - x‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hnorm_t hM_pos.le) hnorm_pos.le
          _ = M * ‖y - x‖ ^ 2 := by ring
      have hmvt' : ‖γ 1 - γ 0‖ ≤ (M * ‖y - x‖ ^ 2) * (1 - 0) :=
        norm_image_sub_le_of_norm_deriv_le_segment'
          (fun t ht => (hγ_deriv t ht).hasDerivWithinAt)
          (fun t ht => by
            have := hγ_bound t ht
            rwa [(hγ_deriv t ⟨ht.1, ht.2.le⟩).deriv] at this)
          1 ⟨zero_le_one, le_rfl⟩
      have hγ1 : γ 1 = φ y := by simp [γ]
      have hγ0 : γ 0 = 0 := by simp [γ, hφx]
      rw [hγ1, hγ0, sub_zero, sub_zero, mul_one, Real.norm_eq_abs] at hmvt'
      exact le_trans (le_abs_self _) hmvt'
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp [hφx, Real.zero_rpow (by linarith : (p + 1) / 2 ≠ 0)]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set K : ℝ := M ^ ((p + 1) / 2) with hK_def
  have hK_pos : 0 < K := Real.rpow_pos_of_pos hM_pos _
  set δ0 : ℝ := min r ((ε / K) ^ (1 / p)) with hδ0_def
  have hδ0_pos : 0 < δ0 := lt_min hr_pos (Real.rpow_pos_of_pos (div_pos hε hK_pos) _)
  filter_upwards [Metric.ball_mem_nhds (0 : Point3) hδ0_pos] with h hh
  have hh_lt : ‖h‖ < δ0 := by simpa [Metric.mem_ball, dist_eq_norm] using hh
  have hh_r : x + h ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa using lt_of_lt_of_le hh_lt (min_le_left _ _)
  have hφ_ge : 0 ≤ φ (x + h) := hφ_nonneg (x + h) ((hr_sub hh_r).2)
  have hφ_le : φ (x + h) ≤ M * ‖h‖ ^ 2 := by
    simpa using hquad (x + h) hh_r
  have hpow_le : (φ (x + h)) ^ ((p + 1) / 2) ≤ K * ‖h‖ ^ (p + 1) := by
    calc (φ (x + h)) ^ ((p + 1) / 2)
        ≤ (M * ‖h‖ ^ 2) ^ ((p + 1) / 2) :=
          Real.rpow_le_rpow hφ_ge hφ_le (by linarith)
      _ = M ^ ((p + 1) / 2) * (‖h‖ ^ 2) ^ ((p + 1) / 2) :=
          Real.mul_rpow hM_pos.le (by positivity)
      _ = K * ‖h‖ ^ (p + 1) := by
          rw [← hK_def, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg h)]
          congr 2; ring
  have hnorm_pow : ‖(φ (x + h)) ^ ((p + 1) / 2)‖ = (φ (x + h)) ^ ((p + 1) / 2) :=
    Real.norm_of_nonneg (Real.rpow_nonneg hφ_ge _)
  rw [hnorm_pow]
  by_cases hh0 : ‖h‖ = 0
  · rw [hh0] at hpow_le ⊢
    rw [Real.zero_rpow (by linarith : p + 1 ≠ 0), mul_zero] at hpow_le
    linarith [Real.rpow_nonneg hφ_ge ((p + 1) / 2)]
  · have hh_pos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh0)
    have hh_p : ‖h‖ ^ p ≤ ε / K := by
      have h1 : ‖h‖ ≤ (ε / K) ^ (1 / p) := (lt_of_lt_of_le hh_lt (min_le_right _ _)).le
      calc ‖h‖ ^ p ≤ ((ε / K) ^ (1 / p)) ^ p := Real.rpow_le_rpow hh_pos.le h1 hp.le
        _ = (ε / K) ^ ((1 / p) * p) := (Real.rpow_mul (div_pos hε hK_pos).le _ _).symm
        _ = ε / K := by rw [one_div_mul_cancel hp.ne', Real.rpow_one]
    have hsplit : ‖h‖ ^ (p + 1) = ‖h‖ ^ p * ‖h‖ := by
      rw [Real.rpow_add hh_pos, Real.rpow_one]
    calc (φ (x + h)) ^ ((p + 1) / 2)
        ≤ K * ‖h‖ ^ (p + 1) := hpow_le
      _ = K * (‖h‖ ^ p * ‖h‖) := by rw [hsplit]
      _ ≤ K * ((ε / K) * ‖h‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh_p hh_pos.le) hK_pos.le
      _ = ε * ‖h‖ := by field_simp

/-- Pointwise limit of `grad3 ((φ + δ)^((p+1)/2) / η)` as `δ ↓ 0` for `0 < p` at EVERY `x ∈ Ω`. -/
lemma tendsto_grad3_rpow_div {Ω : Set Point3} (hΩ : IsOpen Ω)
    {φ η : Point3 → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) (hη : ContDiffOn ℝ 2 η Ω)
    (hφ_nonneg : ∀ y ∈ Ω, 0 ≤ φ y) (hη_pos : ∀ y ∈ Ω, 0 < η y)
    {p : ℝ} (hp : 0 < p) {x : Point3} (hx : x ∈ Ω) :
    Tendsto (fun δ : ℝ => ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2)
      (𝓝[>] 0)
      (𝓝 (‖grad3 (fun y => (φ y) ^ ((p + 1) / 2) / η y) x‖ ^ 2)) := by
  have hdφ := differentiableAt_of_contDiffOn hΩ (by decide) hφ hx
  have hdη := differentiableAt_of_contDiffOn hΩ (by decide) hη hx
  have hηx : 0 < η x := hη_pos x hx
  have hgrad_delta : ∀ δ > 0,
      grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x =
        (((p + 1) / 2 * (φ x + δ) ^ ((p - 1) / 2)) / η x) • grad3 φ x -
        ((φ x + δ) ^ ((p + 1) / 2) / (η x) ^ 2) • grad3 η x := by
    intro δ hδ
    have hpos : 0 < φ x + δ := by linarith [hφ_nonneg x hx]
    have hd_φδ : DifferentiableAt ℝ (fun y => φ y + δ) x := hdφ.add (differentiableAt_const δ)
    have hdu : DifferentiableAt ℝ (fun y => (φ y + δ) ^ ((p + 1) / 2)) x :=
      differentiableAt_rpow_of_pos hd_φδ hpos.ne'
    ext i
    simp only [grad3_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [partial3_div i _ η hdu hdη hηx.ne']
    have hpu : partial3 i (fun y => (φ y + δ) ^ ((p + 1) / 2)) x =
        ((p + 1) / 2) * (φ x + δ) ^ ((p - 1) / 2) * partial3 i φ x := by
      have hd1 : HasDerivAt (fun t : ℝ => t ^ ((p + 1) / 2))
          (((p + 1) / 2) * (φ x + δ) ^ ((p - 1) / 2)) (φ x + δ) := by
        have := Real.hasDerivAt_rpow_const (p := (p + 1) / 2) (Or.inl hpos.ne')
        have hexp : (p + 1) / 2 - 1 = (p - 1) / 2 := by ring
        rwa [hexp] at this
      rw [partial3_comp_real i hd1 hd_φδ, partial3_add_const i φ δ hdφ]
    rw [hpu]
    have hη_ne : η x ≠ 0 := hηx.ne'
    field_simp
  have hvec_lim :
      Tendsto (fun δ : ℝ => grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x)
        (𝓝[>] 0) (𝓝 (grad3 (fun y => (φ y) ^ ((p + 1) / 2) / η y) x)) := by
    rcases eq_or_lt_of_le (hφ_nonneg x hx) with hφ0 | hφ_pos
    · have ⟨hfd0, hdu0⟩ := hasFDerivAt_rpow_zero_of_isLocalMin hΩ hφ hφ_nonneg hp hx hφ0.symm
      have hgradφ0 : grad3 φ x = 0 := by
        ext i; simp [grad3_apply, partial3, hfd0]
      have hgrad_lim0 : grad3 (fun y => (φ y) ^ ((p + 1) / 2) / η y) x = 0 := by
        ext i
        rw [grad3_apply, partial3_div i _ η hdu0.differentiableAt hdη hηx.ne']
        have hp0 : partial3 i (fun y => (φ y) ^ ((p + 1) / 2)) x = 0 := by
          simp [partial3, hdu0.fderiv]
        rw [hp0, ← hφ0, Real.zero_rpow (by linarith : (p + 1) / 2 ≠ 0)]
        simp
      rw [hgrad_lim0]
      have htend_pow : Tendsto (fun δ : ℝ => -(δ ^ ((p + 1) / 2) / (η x) ^ 2) • grad3 η x)
          (𝓝[>] 0) (𝓝 (-(0 / (η x) ^ 2) • grad3 η x)) := by
        have h1 : Tendsto (fun δ : ℝ => δ ^ ((p + 1) / 2)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ ((p + 1) / 2))) :=
          (Real.continuous_rpow_const (by linarith)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rw [Real.zero_rpow (by linarith : (p + 1) / 2 ≠ 0)] at h1
        exact ((h1.div_const ((η x) ^ 2)).neg).smul_const (grad3 η x)
      simp only [zero_div, neg_zero, zero_smul] at htend_pow
      refine htend_pow.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      rw [hgrad_delta δ hδ, hgradφ0, smul_zero, zero_sub, ← hφ0, zero_add, neg_smul]
    · have hgrad_lim :
          grad3 (fun y => (φ y) ^ ((p + 1) / 2) / η y) x =
            (((p + 1) / 2 * (φ x) ^ ((p - 1) / 2)) / η x) • grad3 φ x -
            ((φ x) ^ ((p + 1) / 2) / (η x) ^ 2) • grad3 η x := by
        have hdu : DifferentiableAt ℝ (fun y => (φ y) ^ ((p + 1) / 2)) x :=
          ((Real.hasDerivAt_rpow_const (p := (p + 1) / 2) (Or.inl hφ_pos.ne')).comp_hasFDerivAt x
            hdφ.hasFDerivAt).differentiableAt
        ext i
        simp only [grad3_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [partial3_div i _ η hdu hdη hηx.ne']
        have hpu : partial3 i (fun y => (φ y) ^ ((p + 1) / 2)) x =
            ((p + 1) / 2) * (φ x) ^ ((p - 1) / 2) * partial3 i φ x := by
          have hd1 : HasDerivAt (fun t : ℝ => t ^ ((p + 1) / 2))
              (((p + 1) / 2) * (φ x) ^ ((p - 1) / 2)) (φ x) := by
            have := Real.hasDerivAt_rpow_const (p := (p + 1) / 2) (Or.inl hφ_pos.ne')
            have hexp : (p + 1) / 2 - 1 = (p - 1) / 2 := by ring
            rwa [hexp] at this
          exact partial3_comp_real i hd1 hdφ
        rw [hpu]
        have hη_ne : η x ≠ 0 := hηx.ne'
        field_simp
      rw [hgrad_lim]
      have ht1 : Tendsto (fun δ : ℝ => (((p + 1) / 2 * (φ x + δ) ^ ((p - 1) / 2)) / η x) • grad3 φ x)
          (𝓝[>] 0) (𝓝 ((((p + 1) / 2 * (φ x) ^ ((p - 1) / 2)) / η x) • grad3 φ x)) := by
        have hc : ContinuousAt (fun δ : ℝ => (φ x + δ) ^ ((p - 1) / 2)) 0 :=
          (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by change φ x + 0 ≠ 0; linarith))
        have h1 := (((hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).const_mul ((p + 1) / 2)).div_const
          (η x)).smul_const (grad3 φ x)
        simpa [add_zero] using h1
      have ht2 : Tendsto (fun δ : ℝ => ((φ x + δ) ^ ((p + 1) / 2) / (η x) ^ 2) • grad3 η x)
          (𝓝[>] 0) (𝓝 (((φ x) ^ ((p + 1) / 2) / (η x) ^ 2) • grad3 η x)) := by
        have hc : ContinuousAt (fun δ : ℝ => (φ x + δ) ^ ((p + 1) / 2)) 0 :=
          (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by change φ x + 0 ≠ 0; linarith))
        have h1 := ((hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).div_const ((η x) ^ 2)).smul_const
          (grad3 η x)
        simpa [add_zero] using h1
      refine (ht1.sub ht2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact (hgrad_delta δ hδ).symm
  exact (continuous_norm.pow 2).continuousAt.tendsto.comp hvec_lim

/-! ### 4. Unified regularized Green–Sturm–Picone inequality (finite `ε, δ > 0`) -/

/-- For any fixed smooth pair `(W, η)` on `closure D.Ω` satisfying the regularized Sturm–Picone
inequality `S_{η,c}[W] ≤ 0`, proves the exact `(ε, δ)` bulk inequality for all `δ > 0`. -/
lemma master_reg_bound_delta (D : DiodeDomain) {V p : ℝ} (_hV : 0 < V) (hp0 : 0 ≤ p) (_hp1 : p < 1)
    {φ W η : Point3 → ℝ} {gW gη : Point3 → Point3}
    (hcontOn_φ : ContinuousOn φ (closure D.Ω))
    (hcontDiff_φ : ContDiffOn ℝ 2 φ D.Ω)
    (hcontOn_grad_φ : ContinuousOn (grad3 φ) (closure D.Ω))
    (hφ_nonneg : ∀ x ∈ closure D.Ω, 0 ≤ φ x)
    (hlap_nonneg : ∀ x ∈ D.Ω, 0 ≤ laplacian3 φ x)
    (hφ_Γ₀ : ∀ x ∈ D.Γ₀, φ x = 0)
    (hφ_Γ₁_le : ∀ x ∈ D.Γ₁, φ x ≤ V)
    (hφ_ΓN : ∀ x ∈ D.ΓN, inner ℝ (grad3 φ x) (D.ν x) = 0)
    (hint_grad_φ_Γ₀ : IntegrableOn (fun x => inner ℝ (grad3 φ x) (D.ν x)) D.Γ₀ D.σ₀)
    (hint_lap_φ : IntegrableOn (laplacian3 φ) D.Ω volume)
    (_hint_grad_sq_φ : IntegrableOn (fun x => ‖grad3 φ x‖ ^ 2) D.Ω volume)
    (hcontDiff_W : ContDiffOn ℝ 2 W D.Ω)
    (hcontOn_W : ContinuousOn W (closure D.Ω))
    (hgW_eq : ∀ x ∈ D.Ω, gW x = grad3 W x)
    (hcontOn_gW : ContinuousOn gW (closure D.Ω))
    (hcontDiff_η : ContDiffOn ℝ 2 η D.Ω)
    (hcontOn_η : ContinuousOn η (closure D.Ω))
    (hgη_eq : ∀ x ∈ D.Ω, gη x = grad3 η x)
    (hcontOn_gη : ContinuousOn gη (closure D.Ω))
    (hW_nonneg : ∀ x ∈ closure D.Ω, 0 ≤ W x)
    (hη_pos_cl : ∀ x ∈ closure D.Ω, 0 < η x)
    (hW_Γ₁ : ∀ x ∈ D.Γ₁, W x = 0)
    (hgrad_W_Γ₁ : ∀ x ∈ D.Γ₁, inner ℝ (gW x) (D.ν x) ≤ 0)
    (hgrad_W_ΓN : ∀ x ∈ D.ΓN, inner ℝ (gW x) (D.ν x) = 0)
    (hgrad_η_ΓN : ∀ x ∈ D.ΓN, inner ℝ (gη x) (D.ν x) = 0)
    (hint_grad_W_Γ₀ : IntegrableOn (fun x => inner ℝ (gW x) (D.ν x)) D.Γ₀ D.σ₀)
    (hint_grad_W_Γ₁ : IntegrableOn (fun x => inner ℝ (gW x) (D.ν x)) D.Γ₁ D.σ₁)
    (hint_grad_η_Γ₀ : IntegrableOn (fun x => inner ℝ (gη x) (D.ν x)) D.Γ₀ D.σ₀)
    (hSP : ∀ x ∈ D.Ω,
      laplacian3 W x +
        (4 * p / (p + 1)) * (inner ℝ (grad3 W x) (grad3 η x) / η x) +
        (4 * p / (p + 1)) * W x * (laplacian3 η x / η x) ≤ 0)
    (hInt_lap_W : IntegrableOn (laplacian3 W) D.Ω volume)
    (hInt_lap_η : IntegrableOn (laplacian3 η) D.Ω volume) :
    ∃ C_Γ₀_p C_Γ₀ : ℝ, ∀ δ > 0,
      IntegrableOn (fun x =>
        W x * ((p + 1) * (φ x) ^ p * laplacian3 φ x +
          (4 * p / (p + 1)) * (η x) ^ 2 *
            ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2)) D.Ω volume ∧
      ∫ x in D.Ω,
        W x * ((p + 1) * (φ x) ^ p * laplacian3 φ x +
          (4 * p / (p + 1)) * (η x) ^ 2 *
            ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2) ≤
      (V + δ) ^ (p + 1) * (-∫ x in D.Γ₁, inner ℝ (gW x) (D.ν x) ∂D.σ₁) +
        δ ^ p * C_Γ₀_p + δ ^ (p + 1) * C_Γ₀ := by
  set c : ℝ := 4 * p / (p + 1)
  have hc0 : 0 ≤ c := by positivity
  refine ⟨∫ x in D.Γ₀, ((p + 1) * W x) * inner ℝ (grad3 φ x) (D.ν x) ∂D.σ₀,
    ∫ x in D.Γ₀, -(inner ℝ (gW x) (D.ν x)) - (c * W x / η x) * inner ℝ (gη x) (D.ν x) ∂D.σ₀, ?_⟩
  intro δ hδ
  have hpos_cl : ∀ x ∈ closure D.Ω, 0 < φ x + δ := fun x hx => by linarith [hφ_nonneg x hx]
  let F : Point3 → Point3 := fun y =>
    (W y * ((p + 1) * (φ y + δ) ^ p)) • grad3 φ y -
    ((φ y + δ) ^ (p + 1)) • gW y -
    (c * W y * (φ y + δ) ^ (p + 1) / η y) • gη y
  let F_int : Point3 → Point3 := fun y =>
    (W y * ((p + 1) * (φ y + δ) ^ p)) • grad3 φ y -
    ((φ y + δ) ^ (p + 1)) • grad3 W y -
    (c * W y * (φ y + δ) ^ (p + 1) / η y) • grad3 η y
  have hF_eq_int : ∀ y ∈ D.Ω, F y = F_int y := fun y hy => by
    simp only [F, F_int, hgW_eq y hy, hgη_eq y hy]
  have hF_cd : ContDiffOn ℝ 1 F D.Ω := by
    have h1 : ContDiffOn ℝ 1 (fun y => (φ y + δ) ^ p) D.Ω :=
      ((hcontDiff_φ.of_le (by norm_num)).add contDiffOn_const).rpow_const_of_ne
        (fun y hy => (hpos_cl y (subset_closure hy)).ne')
    have h2 : ContDiffOn ℝ 1 (fun y => (φ y + δ) ^ (p + 1)) D.Ω :=
      ((hcontDiff_φ.of_le (by norm_num)).add contDiffOn_const).rpow_const_of_ne
        (fun y hy => (hpos_cl y (subset_closure hy)).ne')
    have hW1 : ContDiffOn ℝ 1 W D.Ω := hcontDiff_W.of_le (by norm_num)
    have hη1 : ContDiffOn ℝ 1 η D.Ω := hcontDiff_η.of_le (by norm_num)
    have hF_int_cd : ContDiffOn ℝ 1 F_int D.Ω :=
      ((hW1.mul (contDiffOn_const.mul h1)).smul (contDiffOn_grad3 D.isOpen_Ω hcontDiff_φ)).sub
        (h2.smul (contDiffOn_grad3 D.isOpen_Ω hcontDiff_W)) |>.sub
        ((((contDiffOn_const.mul hW1).mul h2).div hη1 (fun y hy => (hη_pos_cl y (subset_closure hy)).ne')).smul
          (contDiffOn_grad3 D.isOpen_Ω hcontDiff_η))
    exact hF_int_cd.congr hF_eq_int
  have hF_cont : ContinuousOn F (closure D.Ω) := by
    have h1 : ContinuousOn (fun y => (φ y + δ) ^ p) (closure D.Ω) :=
      (hcontOn_φ.add continuousOn_const).rpow_const (fun y hy => Or.inl (hpos_cl y hy).ne')
    have h2 : ContinuousOn (fun y => (φ y + δ) ^ (p + 1)) (closure D.Ω) :=
      (hcontOn_φ.add continuousOn_const).rpow_const (fun y hy => Or.inl (hpos_cl y hy).ne')
    exact ((hcontOn_W.mul (continuousOn_const.mul h1)).smul hcontOn_grad_φ).sub
      (h2.smul hcontOn_gW) |>.sub
      ((((continuousOn_const.mul hcontOn_W).mul h2).div hcontOn_η
        (fun y hy => (hη_pos_cl y hy).ne')).smul hcontOn_gη)
  -- Helper: any continuous function on compact `closure D.Ω` multiplies an `IntegrableOn` to `IntegrableOn`
  have mul_bdd_int : ∀ {μ : Measure Point3} {s : Set Point3}, MeasurableSet s → s ⊆ closure D.Ω →
      ∀ {a b : Point3 → ℝ}, ContinuousOn a (closure D.Ω) → IntegrableOn b s μ →
      IntegrableOn (fun x => a x * b x) s μ := by
    intro μ s hs_meas hs a b ha hb
    rcases D.isCompact_closure_Ω.exists_bound_of_continuousOn ha with ⟨M, hM⟩
    refine hb.bdd_mul (c := M) ((ha.mono hs).aestronglyMeasurable hs_meas) ?_
    filter_upwards [ae_restrict_mem hs_meas] with x hx
    exact hM x (hs hx)
  have hcont_p : ContinuousOn (fun y => (φ y + δ) ^ p) (closure D.Ω) :=
    (hcontOn_φ.add continuousOn_const).rpow_const (fun y hy => Or.inl (hpos_cl y hy).ne')
  have hcont_p1 : ContinuousOn (fun y => (φ y + δ) ^ (p + 1)) (closure D.Ω) :=
    (hcontOn_φ.add continuousOn_const).rpow_const (fun y hy => Or.inl (hpos_cl y hy).ne')
  have hcont_pm1 : ContinuousOn (fun y => (φ y + δ) ^ (p - 1)) (closure D.Ω) :=
    (hcontOn_φ.add continuousOn_const).rpow_const (fun y hy => Or.inl (hpos_cl y hy).ne')
  have hcont_invη : ContinuousOn (fun y => (η y)⁻¹) (closure D.Ω) :=
    hcontOn_η.inv₀ (fun y hy => (hη_pos_cl y hy).ne')
  have hInt_grad_div_sq :
      IntegrableOn (fun x => W x * (c * (η x) ^ 2 *
        ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2)) D.Ω volume := by
    have hpt : ∀ x ∈ D.Ω,
        ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2 ≤
          2 * (((p + 1) / 2) ^ 2 * (φ x + δ) ^ (p - 1) / (η x) ^ 2) * ‖grad3 φ x‖ ^ 2 +
          2 * ((φ x + δ) ^ (p + 1) / (η x) ^ 4) * ‖grad3 η x‖ ^ 2 := by
      intro x hx
      have hdφ := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) hcontDiff_φ hx
      have hdη := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) hcontDiff_η hx
      have hηx := hη_pos_cl x (subset_closure hx)
      have hpos := hpos_cl x (subset_closure hx)
      have hd_φδ : DifferentiableAt ℝ (fun y => φ y + δ) x := hdφ.add (differentiableAt_const δ)
      have hdu : DifferentiableAt ℝ (fun y => (φ y + δ) ^ ((p + 1) / 2)) x :=
        differentiableAt_rpow_of_pos hd_φδ hpos.ne'
      have hge : grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x =
          (((p + 1) / 2 * (φ x + δ) ^ ((p - 1) / 2)) / η x) • grad3 φ x -
          ((φ x + δ) ^ ((p + 1) / 2) / (η x) ^ 2) • grad3 η x := by
        ext i
        simp only [grad3_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [partial3_div i _ η hdu hdη hηx.ne']
        have hpu : partial3 i (fun y => (φ y + δ) ^ ((p + 1) / 2)) x =
            ((p + 1) / 2) * (φ x + δ) ^ ((p - 1) / 2) * partial3 i φ x := by
          have hd1 : HasDerivAt (fun t : ℝ => t ^ ((p + 1) / 2))
              (((p + 1) / 2) * (φ x + δ) ^ ((p - 1) / 2)) (φ x + δ) := by
            have := Real.hasDerivAt_rpow_const (p := (p + 1) / 2) (Or.inl hpos.ne')
            have hexp : (p + 1) / 2 - 1 = (p - 1) / 2 := by ring
            rwa [hexp] at this
          rw [partial3_comp_real i hd1 hd_φδ, partial3_add_const i φ δ hdφ]
        rw [hpu]
        have hη_ne : η x ≠ 0 := hηx.ne'
        field_simp
      rw [hge]
      set a := (((p + 1) / 2 * (φ x + δ) ^ ((p - 1) / 2)) / η x) • grad3 φ x
      set b := ((φ x + δ) ^ ((p + 1) / 2) / (η x) ^ 2) • grad3 η x
      have htri : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
        have h1 : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
        have h2 : (‖a‖ + ‖b‖) ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
        exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2
      have ha_sq : ‖a‖ ^ 2 = (((p + 1) / 2) ^ 2 * (φ x + δ) ^ (p - 1) / (η x) ^ 2) * ‖grad3 φ x‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, mul_pow]
        have hpow2 : ((φ x + δ) ^ ((p - 1) / 2)) ^ 2 = (φ x + δ) ^ (p - 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; congr 1; norm_num
        rw [hpow2]
      have hb_sq : ‖b‖ ^ 2 = ((φ x + δ) ^ (p + 1) / (η x) ^ 4) * ‖grad3 η x‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, ← pow_mul]
        have hpow2 : ((φ x + δ) ^ ((p + 1) / 2)) ^ 2 = (φ x + δ) ^ (p + 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; congr 1; norm_num
        rw [hpow2]
      rw [ha_sq, hb_sq] at htri
      linarith
    -- Since `grad3 φ` and `grad3 η` are continuous on compact `closure D.Ω`, the RHS is integrable!
    have hcont_bound : ContinuousOn (fun x =>
        W x * (c * (η x) ^ 2 *
          (2 * (((p + 1) / 2) ^ 2 * (φ x + δ) ^ (p - 1) / (η x) ^ 2) * ‖grad3 φ x‖ ^ 2 +
           2 * ((φ x + δ) ^ (p + 1) / (η x) ^ 4) * ‖gη x‖ ^ 2))) (closure D.Ω) := by
      have h1 : ContinuousOn (fun x => 2 * (((p + 1) / 2) ^ 2 * (φ x + δ) ^ (p - 1) / (η x) ^ 2) *
          ‖grad3 φ x‖ ^ 2) (closure D.Ω) :=
        (continuousOn_const.mul ((continuousOn_const.mul hcont_pm1).div (hcontOn_η.pow 2)
          (fun y hy => pow_ne_zero 2 (hη_pos_cl y hy).ne'))).mul (hcontOn_grad_φ.norm.pow 2)
      have h2 : ContinuousOn (fun x => 2 * ((φ x + δ) ^ (p + 1) / (η x) ^ 4) *
          ‖gη x‖ ^ 2) (closure D.Ω) :=
        (continuousOn_const.mul (hcont_p1.div (hcontOn_η.pow 4)
          (fun y hy => pow_ne_zero 4 (hη_pos_cl y hy).ne'))).mul (hcontOn_gη.norm.pow 2)
      exact hcontOn_W.mul ((continuousOn_const.mul (hcontOn_η.pow 2)).mul (h1.add h2))
    have hInt_bound : IntegrableOn (fun x =>
        W x * (c * (η x) ^ 2 *
          (2 * (((p + 1) / 2) ^ 2 * (φ x + δ) ^ (p - 1) / (η x) ^ 2) * ‖grad3 φ x‖ ^ 2 +
           2 * ((φ x + δ) ^ (p + 1) / (η x) ^ 4) * ‖gη x‖ ^ 2))) D.Ω volume :=
      (hcont_bound.integrableOn_compact D.isCompact_closure_Ω).mono_set subset_closure
    have hmeas : AEStronglyMeasurable (fun x => W x * (c * (η x) ^ 2 *
        ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2)) (volume.restrict D.Ω) := by
      have hcd_q : ContDiffOn ℝ 1 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) D.Ω :=
        ((hcontDiff_φ.of_le (by norm_num)).add contDiffOn_const).rpow_const_of_ne
          (fun y hy => (hpos_cl y (subset_closure hy)).ne') |>.div
          (hcontDiff_η.of_le (by norm_num)) (fun y hy => (hη_pos_cl y (subset_closure hy)).ne')
      have hcont_g : ContinuousOn (grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y)) D.Ω := by
        have h1 : ContinuousOn (fderiv ℝ (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y)) D.Ω := by
          have h2 := (hcd_q.continuousOn_fderivWithin D.isOpen_Ω.uniqueDiffOn (by decide))
          exact h2.congr fun y hy => (fderivWithin_of_isOpen D.isOpen_Ω hy).symm
        have hpi : ContinuousOn (fun x (i : Fin 3) =>
            partial3 i (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x) D.Ω :=
          continuousOn_pi.mpr fun i =>
            (ContinuousLinearMap.apply ℝ ℝ (e3 i)).continuous.comp_continuousOn h1
        exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn hpi
      have hc_all : ContinuousOn (fun x => W x * (c * (η x) ^ 2 *
          ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2)) D.Ω :=
        (hcontOn_W.mono subset_closure).mul
          ((continuousOn_const.mul ((hcontOn_η.mono subset_closure).pow 2)).mul (hcont_g.norm.pow 2))
      exact hc_all.aestronglyMeasurable D.isOpen_Ω.measurableSet
    refine hInt_bound.mono' hmeas ?_
    filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet] with x hx
    have hnonneg : 0 ≤ W x * (c * (η x) ^ 2 *
        ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2) := by
      have hW0 := hW_nonneg x (subset_closure hx)
      positivity
    rw [Real.norm_of_nonneg hnonneg, hgη_eq x hx]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hpt x hx) (by positivity))
      (hW_nonneg x (subset_closure hx))
  have hInt_term1 : IntegrableOn (fun x => W x * ((p + 1) * (φ x + δ) ^ p * laplacian3 φ x)) D.Ω volume := by
    have hcont : ContinuousOn (fun x => W x * ((p + 1) * (φ x + δ) ^ p)) (closure D.Ω) :=
      hcontOn_W.mul (continuousOn_const.mul hcont_p)
    have h1 := mul_bdd_int D.isOpen_Ω.measurableSet subset_closure hcont hint_lap_φ
    refine h1.congr_fun (fun x _ => by ring) D.isOpen_Ω.measurableSet
  have hInt_SP : IntegrableOn (fun x => (φ x + δ) ^ (p + 1) *
      (laplacian3 W x + c * (inner ℝ (grad3 W x) (grad3 η x) / η x) +
        c * W x * (laplacian3 η x / η x))) D.Ω volume := by
    have h1 := mul_bdd_int D.isOpen_Ω.measurableSet subset_closure hcont_p1 hInt_lap_W
    have h2 : IntegrableOn (fun x => (φ x + δ) ^ (p + 1) *
        (c * (inner ℝ (grad3 W x) (grad3 η x) / η x))) D.Ω volume := by
      have hc2 : ContinuousOn (fun x => (φ x + δ) ^ (p + 1) *
          (c * (inner ℝ (gW x) (gη x) / η x))) (closure D.Ω) :=
        hcont_p1.mul (continuousOn_const.mul ((hcontOn_gW.inner hcontOn_gη).div hcontOn_η
          (fun y hy => (hη_pos_cl y hy).ne')))
      exact IntegrableOn.congr_fun ((hc2.integrableOn_compact D.isCompact_closure_Ω).mono_set subset_closure)
        (fun x hx => by rw [hgW_eq x hx, hgη_eq x hx]) D.isOpen_Ω.measurableSet
    have h3 : IntegrableOn (fun x => ((φ x + δ) ^ (p + 1) * (c * W x / η x)) * laplacian3 η x)
        D.Ω volume := by
      have hc3 : ContinuousOn (fun x => (φ x + δ) ^ (p + 1) * (c * W x / η x)) (closure D.Ω) :=
        hcont_p1.mul ((continuousOn_const.mul hcontOn_W).div hcontOn_η
          (fun y hy => (hη_pos_cl y hy).ne'))
      exact mul_bdd_int D.isOpen_Ω.measurableSet subset_closure hc3 hInt_lap_η
    exact IntegrableOn.congr_fun ((h1.add h2).add h3) (fun x _ => by
      dsimp only [Pi.add_apply]; ring) D.isOpen_Ω.measurableSet
  have hdiv_F : ∀ x ∈ D.Ω, div3 F x =
      W x * ((p + 1) * (φ x + δ) ^ p * laplacian3 φ x +
        c * (η x) ^ 2 * ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2) -
      (φ x + δ) ^ (p + 1) *
        (laplacian3 W x + c * (inner ℝ (grad3 W x) (grad3 η x) / η x) +
          c * W x * (laplacian3 η x / η x)) := by
    intro x hx
    have hcongr : div3 F x = div3 F_int x := by
      unfold div3
      refine Finset.sum_congr rfl fun i _ => partial3_congr_nhds i ?_
      filter_upwards [D.isOpen_Ω.mem_nhds hx] with y hy
      exact congrArg (fun v : Point3 => v i) (hF_eq_int y hy)
    rw [hcongr]
    exact div3_master_field D.isOpen_Ω hcontDiff_φ hcontDiff_W hcontDiff_η hp0 hδ
      (fun y hy => hφ_nonneg y (subset_closure hy))
      (fun y hy => hη_pos_cl y (subset_closure hy)) hx
  have hInt_divF : IntegrableOn (div3 F) D.Ω volume := by
    have hsum := (hInt_term1.add hInt_grad_div_sq).sub hInt_SP
    refine IntegrableOn.congr_fun hsum (fun x hx => ?_) D.isOpen_Ω.measurableSet
    dsimp only [Pi.sub_apply, Pi.add_apply]
    rw [hdiv_F x hx]; ring
  -- Boundary integrability on Γ₀, Γ₁, Γ_N
  have hF_ΓN : ∀ x ∈ D.ΓN, inner ℝ (F x) (D.ν x) = 0 := by
    intro x hx
    simp only [F, inner_sub_left, inner_smul_left, conj_trivial,
      hφ_ΓN x hx, hgrad_W_ΓN x hx, hgrad_η_ΓN x hx, mul_zero, sub_zero]
  have hF_Γ₁ : ∀ x ∈ D.Γ₁, inner ℝ (F x) (D.ν x) =
      -((φ x + δ) ^ (p + 1)) * inner ℝ (gW x) (D.ν x) := by
    intro x hx
    simp only [F, hW_Γ₁ x hx, zero_mul, mul_zero, zero_div, zero_smul, zero_sub, sub_zero,
      inner_neg_left, inner_smul_left, conj_trivial, neg_mul]
  have hF_Γ₀ : ∀ x ∈ D.Γ₀, inner ℝ (F x) (D.ν x) =
      (W x * ((p + 1) * δ ^ p)) * inner ℝ (grad3 φ x) (D.ν x) -
      δ ^ (p + 1) * inner ℝ (gW x) (D.ν x) -
      δ ^ (p + 1) * ((c * W x / η x) * inner ℝ (gη x) (D.ν x)) := by
    intro x hx
    simp only [F, hφ_Γ₀ x hx, zero_add, inner_sub_left, inner_smul_left, conj_trivial]
    ring
  have hInt_F_Γ₀ : IntegrableOn (fun x => inner ℝ (F x) (D.ν x)) D.Γ₀ D.σ₀ := by
    have h1 := mul_bdd_int D.measurableSet_Γ₀ D.Γ₀_sub
      (hcontOn_W.mul (continuousOn_const (c := (p + 1) * δ ^ p))) hint_grad_φ_Γ₀
    have h2 := hint_grad_W_Γ₀.const_mul (δ ^ (p + 1))
    have h3 := (mul_bdd_int D.measurableSet_Γ₀ D.Γ₀_sub
      (((continuousOn_const (c := c)).mul hcontOn_W).div hcontOn_η (fun y hy => (hη_pos_cl y hy).ne'))
      hint_grad_η_Γ₀).const_mul (δ ^ (p + 1))
    exact IntegrableOn.congr_fun ((h1.sub h2).sub h3) (fun x hx => (hF_Γ₀ x hx).symm) D.measurableSet_Γ₀
  have hInt_F_Γ₁ : IntegrableOn (fun x => inner ℝ (F x) (D.ν x)) D.Γ₁ D.σ₁ := by
    have h1 := mul_bdd_int D.measurableSet_Γ₁ D.Γ₁_sub hcont_p1.neg hint_grad_W_Γ₁
    exact h1.congr_fun (fun x hx => (hF_Γ₁ x hx).symm) D.measurableSet_Γ₁
  have hInt_F_ΓN : IntegrableOn (fun x => inner ℝ (F x) (D.ν x)) D.ΓN D.σN :=
    IntegrableOn.congr_fun (integrableOn_zero (μ := D.σN) (s := D.ΓN))
      (fun x hx => (hF_ΓN x hx).symm) D.measurableSet_ΓN
  have hgreen := D.gauss_green F hF_cd hF_cont hInt_divF hInt_F_Γ₀ hInt_F_Γ₁ hInt_F_ΓN
  -- Lower bound LHS: drop `-U_δ^2 * S[W] ≥ 0` and replace `(φ + δ)^p ≥ φ^p`
  have hlhs_int : IntegrableOn (fun x =>
      W x * ((p + 1) * (φ x) ^ p * laplacian3 φ x +
        c * (η x) ^ 2 * ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2)) D.Ω volume := by
    have h1 : IntegrableOn (fun x => W x * ((p + 1) * (φ x) ^ p * laplacian3 φ x)) D.Ω volume := by
      have hcont : ContinuousOn (fun x => W x * ((p + 1) * (φ x) ^ p)) (closure D.Ω) :=
        hcontOn_W.mul (continuousOn_const.mul
          (hcontOn_φ.rpow_const (fun y hy => Or.inr hp0)))
      exact (mul_bdd_int D.isOpen_Ω.measurableSet subset_closure hcont hint_lap_φ).congr_fun
        (fun x _ => by ring) D.isOpen_Ω.measurableSet
    exact IntegrableOn.congr_fun (h1.add hInt_grad_div_sq) (fun x _ => by
      dsimp only [Pi.add_apply]; ring) D.isOpen_Ω.measurableSet
  have hlhs_le :
      ∫ x in D.Ω,
        W x * ((p + 1) * (φ x) ^ p * laplacian3 φ x +
          c * (η x) ^ 2 * ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2) ≤
      ∫ x in D.Ω, div3 F x := by
    refine setIntegral_mono_on hlhs_int hInt_divF D.isOpen_Ω.measurableSet fun x hx => ?_
    rw [hdiv_F x hx]
    have hSP_nonpos : (φ x + δ) ^ (p + 1) *
        (laplacian3 W x + c * (inner ℝ (grad3 W x) (grad3 η x) / η x) +
          c * W x * (laplacian3 η x / η x)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (hpos_cl x (subset_closure hx)).le _)
        (hSP x hx)
    have hpow_le : (φ x) ^ p ≤ (φ x + δ) ^ p :=
      Real.rpow_le_rpow (hφ_nonneg x (subset_closure hx)) (by linarith) hp0
    have hterm1_le : W x * ((p + 1) * (φ x) ^ p * laplacian3 φ x) ≤
        W x * ((p + 1) * (φ x + δ) ^ p * laplacian3 φ x) := by
      refine mul_le_mul_of_nonneg_left ?_ (hW_nonneg x (subset_closure hx))
      refine mul_le_mul_of_nonneg_right ?_ (hlap_nonneg x hx)
      exact mul_le_mul_of_nonneg_left hpow_le (by linarith)
    linarith [show W x * ((p + 1) * (φ x) ^ p * laplacian3 φ x +
        c * (η x) ^ 2 * ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2) =
        W x * ((p + 1) * (φ x) ^ p * laplacian3 φ x) +
        W x * (c * (η x) ^ 2 * ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2) by ring,
      show W x * ((p + 1) * (φ x + δ) ^ p * laplacian3 φ x +
        c * (η x) ^ 2 * ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2) =
        W x * ((p + 1) * (φ x + δ) ^ p * laplacian3 φ x) +
        W x * (c * (η x) ^ 2 * ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2) by ring]
  -- Upper bound RHS boundary terms on Γ₀, Γ₁, Γ_N
  have hΓN_int : ∫ x in D.ΓN, inner ℝ (F x) (D.ν x) ∂D.σN = 0 := by
    rw [setIntegral_congr_fun D.measurableSet_ΓN hF_ΓN]; simp
  have hΓ₁_le : ∫ x in D.Γ₁, inner ℝ (F x) (D.ν x) ∂D.σ₁ ≤
      (V + δ) ^ (p + 1) * (-∫ x in D.Γ₁, inner ℝ (gW x) (D.ν x) ∂D.σ₁) := by
    have hmul : (V + δ) ^ (p + 1) * (-∫ x in D.Γ₁, inner ℝ (gW x) (D.ν x) ∂D.σ₁) =
        ∫ x in D.Γ₁, -((V + δ) ^ (p + 1)) * inner ℝ (gW x) (D.ν x) ∂D.σ₁ := by
      rw [integral_const_mul]; ring
    rw [hmul]
    refine setIntegral_mono_on hInt_F_Γ₁ (hint_grad_W_Γ₁.const_mul _) D.measurableSet_Γ₁ fun x hx => ?_
    rw [hF_Γ₁ x hx]
    have hpow : (φ x + δ) ^ (p + 1) ≤ (V + δ) ^ (p + 1) :=
      Real.rpow_le_rpow (hpos_cl x (D.Γ₁_sub hx)).le (by linarith [hφ_Γ₁_le x hx]) (by linarith)
    nlinarith [hgrad_W_Γ₁ x hx]
  have hΓ₀_eq : ∫ x in D.Γ₀, inner ℝ (F x) (D.ν x) ∂D.σ₀ =
      δ ^ p * (∫ x in D.Γ₀, ((p + 1) * W x) * inner ℝ (grad3 φ x) (D.ν x) ∂D.σ₀) +
      δ ^ (p + 1) * (∫ x in D.Γ₀,
        -(inner ℝ (gW x) (D.ν x)) - (c * W x / η x) * inner ℝ (gη x) (D.ν x) ∂D.σ₀) := by
    have hInt_Cp : IntegrableOn (fun x => ((p + 1) * W x) * inner ℝ (grad3 φ x) (D.ν x))
        D.Γ₀ D.σ₀ :=
      mul_bdd_int D.measurableSet_Γ₀ D.Γ₀_sub (continuousOn_const.mul hcontOn_W) hint_grad_φ_Γ₀
    have hInt_C : IntegrableOn (fun x =>
        -(inner ℝ (gW x) (D.ν x)) - (c * W x / η x) * inner ℝ (gη x) (D.ν x))
        D.Γ₀ D.σ₀ :=
      hint_grad_W_Γ₀.neg.sub (mul_bdd_int D.measurableSet_Γ₀ D.Γ₀_sub
        (((continuousOn_const.mul hcontOn_W).div hcontOn_η (fun y hy => (hη_pos_cl y hy).ne')))
        hint_grad_η_Γ₀)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hInt_Cp.const_mul _) (hInt_C.const_mul _)]
    refine setIntegral_congr_fun D.measurableSet_Γ₀ fun x hx => ?_
    rw [hF_Γ₀ x hx]; ring
  exact ⟨hlhs_int, by linarith [hlhs_le, hgreen, hΓN_int, hΓ₁_le, hΓ₀_eq]⟩

/-! ### 5. Fatou limit helper (`ENNReal` → `IntegrableOn` + `ℝ` inequality) -/

/-- General Fatou limit helper: if `f_k ≥ 0` are integrable on `Ω`, `f_k x → f x` for every
`x ∈ Ω`, and `∫_Ω f_k ≤ B_k` with `B_k → B`, then `f` is `IntegrableOn` and `∫_Ω f ≤ B`. -/
lemma integrableOn_and_integral_le_of_tendsto_fatou {Ω : Set Point3} (hΩ : MeasurableSet Ω)
    {fn : ℕ → Point3 → ℝ} {f : Point3 → ℝ} {Bn : ℕ → ℝ} {B : ℝ}
    (hfn_int : ∀ k, IntegrableOn (fn k) Ω volume)
    (hfn_nonneg : ∀ k, ∀ x ∈ Ω, 0 ≤ fn k x)
    (hf_nonneg : ∀ x ∈ Ω, 0 ≤ f x)
    (hpt : ∀ x ∈ Ω, Tendsto (fun k => fn k x) atTop (𝓝 (f x)))
    (hbound : ∀ k, ∫ x in Ω, fn k x ≤ Bn k)
    (hB_nonneg : 0 ≤ B)
    (hBn_lim : Tendsto Bn atTop (𝓝 B)) :
    IntegrableOn f Ω volume ∧ ∫ x in Ω, f x ≤ B := by
  have hfn_meas : ∀ k, AEMeasurable (fun x => ENNReal.ofReal (fn k x)) (volume.restrict Ω) :=
    fun k => (hfn_int k).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hf_aestr : AEStronglyMeasurable f (volume.restrict Ω) :=
    aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ) (fun k => (hfn_int k).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem hΩ] with x hx; exact hpt x hx)
  have hlint_le : ∀ k, ∫⁻ x in Ω, ENNReal.ofReal (fn k x) ≤ ENNReal.ofReal (Bn k) := by
    intro k
    rw [← ofReal_integral_eq_lintegral_ofReal (hfn_int k)
      (by filter_upwards [ae_restrict_mem hΩ] with x hx; exact hfn_nonneg k x hx)]
    exact ENNReal.ofReal_le_ofReal (hbound k)
  have hfatou : ∫⁻ x in Ω, ENNReal.ofReal (f x) ≤
      liminf (fun k => ∫⁻ x in Ω, ENNReal.ofReal (fn k x)) atTop := by
    have h1 : ∫⁻ x in Ω, liminf (fun k => ENNReal.ofReal (fn k x)) atTop ≤
        liminf (fun k => ∫⁻ x in Ω, ENNReal.ofReal (fn k x)) atTop :=
      lintegral_liminf_le' hfn_meas
    have heq : (fun x => liminf (fun k => ENNReal.ofReal (fn k x)) atTop) =ᵐ[volume.restrict Ω]
        fun x => ENNReal.ofReal (f x) := by
      filter_upwards [ae_restrict_mem hΩ] with x hx
      exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hpt x hx)).liminf_eq)
    rwa [lintegral_congr_ae heq] at h1
  have hlim_rhs : liminf (fun k => ∫⁻ x in Ω, ENNReal.ofReal (fn k x)) atTop ≤
      ENNReal.ofReal B := by
    have hlimBn : Tendsto (fun k => ENNReal.ofReal (Bn k)) atTop (𝓝 (ENNReal.ofReal B)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hBn_lim
    rw [← hlimBn.liminf_eq]
    exact liminf_le_liminf (f := (atTop : Filter ℕ)) (Eventually.of_forall hlint_le)
      (by isBoundedDefault) (by isBoundedDefault)
  have hlint_bound : ∫⁻ x in Ω, ENNReal.ofReal (f x) ≤ ENNReal.ofReal B :=
    le_trans hfatou hlim_rhs
  have hf_int : IntegrableOn f Ω volume := by
    refine ⟨hf_aestr, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (by filter_upwards [ae_restrict_mem hΩ] with x hx; exact hf_nonneg x hx)]
    exact lt_of_le_of_lt hlint_bound ENNReal.ofReal_lt_top
  refine ⟨hf_int, ?_⟩
  have hconv := ofReal_integral_eq_lintegral_ofReal hf_int
    (by filter_upwards [ae_restrict_mem hΩ] with x hx; exact hf_nonneg x hx)
  rw [← hconv] at hlint_bound
  exact (ENNReal.ofReal_le_ofReal_iff hB_nonneg).mp hlint_bound

/-- Auxiliary lemma: `grad3 (φ^((p+1)/2) / η_ε) x → grad3 (φ^((p+1)/2) / η) x` as `ε ↓ 0`. -/
lemma tendsto_grad3_rpow_div_eta {Ω : Set Point3} (hΩ : IsOpen Ω)
    {φ η : Point3 → ℝ} {ηε : ℝ → Point3 → ℝ}
    (hφ : ContDiffOn ℝ 2 φ Ω) (hφ_nonneg : ∀ y ∈ Ω, 0 ≤ φ y)
    (hη : ContDiffOn ℝ 2 η Ω) (hη_pos : ∀ y ∈ Ω, 0 < η y)
    (hηε : ∀ ε > 0, ContDiffOn ℝ 2 (ηε ε) Ω) (hηε_pos : ∀ ε > 0, ∀ y ∈ Ω, 0 < ηε ε y)
    (htend_η : ∀ y ∈ Ω, Tendsto (fun ε => ηε ε y) (𝓝[>] 0) (𝓝 (η y)))
    (htend_gη : ∀ y ∈ Ω, Tendsto (fun ε => grad3 (ηε ε) y) (𝓝[>] 0) (𝓝 (grad3 η y)))
    {p : ℝ} (hp : 0 < p) {x : Point3} (hx : x ∈ Ω) :
    Tendsto (fun ε : ℝ => ‖grad3 (fun y => (φ y) ^ ((p + 1) / 2) / ηε ε y) x‖ ^ 2)
      (𝓝[>] 0)
      (𝓝 (‖grad3 (fun y => (φ y) ^ ((p + 1) / 2) / η y) x‖ ^ 2)) := by
  have hdφ := differentiableAt_of_contDiffOn hΩ (by decide) hφ hx
  have hdη := differentiableAt_of_contDiffOn hΩ (by decide) hη hx
  have hdu : DifferentiableAt ℝ (fun y => (φ y) ^ ((p + 1) / 2)) x := by
    rcases eq_or_lt_of_le (hφ_nonneg x hx) with h0 | hpos
    · exact (hasFDerivAt_rpow_zero_of_isLocalMin hΩ hφ hφ_nonneg hp hx h0.symm).2.differentiableAt
    · exact ((Real.hasDerivAt_rpow_const (p := (p + 1) / 2) (Or.inl hpos.ne')).comp_hasFDerivAt x
        hdφ.hasFDerivAt).differentiableAt
  have hformula : ∀ (g : Point3 → ℝ), DifferentiableAt ℝ g x → g x ≠ 0 →
      grad3 (fun y => (φ y) ^ ((p + 1) / 2) / g y) x =
        (1 / g x) • grad3 (fun y => (φ y) ^ ((p + 1) / 2)) x -
        ((φ x) ^ ((p + 1) / 2) / (g x) ^ 2) • grad3 g x := by
    intro g hdg hg0
    ext i
    simp only [grad3_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [partial3_div i _ g hdu hdg hg0]
    field_simp
  have hlim_vec :
      Tendsto (fun ε : ℝ => grad3 (fun y => (φ y) ^ ((p + 1) / 2) / ηε ε y) x)
        (𝓝[>] 0) (𝓝 (grad3 (fun y => (φ y) ^ ((p + 1) / 2) / η y) x)) := by
    rw [hformula η hdη (hη_pos x hx).ne']
    have h1 : Tendsto (fun ε => (1 / ηε ε x) • grad3 (fun y => (φ y) ^ ((p + 1) / 2)) x)
        (𝓝[>] 0) (𝓝 ((1 / η x) • grad3 (fun y => (φ y) ^ ((p + 1) / 2)) x)) :=
      ((tendsto_const_nhds.div (htend_η x hx) (hη_pos x hx).ne')).smul_const _
    have h2 : Tendsto (fun ε => ((φ x) ^ ((p + 1) / 2) / (ηε ε x) ^ 2) • grad3 (ηε ε) x)
        (𝓝[>] 0) (𝓝 (((φ x) ^ ((p + 1) / 2) / (η x) ^ 2) • grad3 η x)) :=
      ((tendsto_const_nhds.div ((htend_η x hx).pow 2) (pow_ne_zero 2 (hη_pos x hx).ne'))).smul
        (htend_gη x hx)
    refine (h1.sub h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hformula (ηε ε) (differentiableAt_of_contDiffOn hΩ (by decide) (hηε ε hε) hx)
      (hηε_pos ε hε x hx).ne').symm
  exact (continuous_norm.pow 2).continuousAt.tendsto.comp hlim_vec

/-- Splitting a nonnegative sum `f + g` that is `IntegrableOn` into both summands being `IntegrableOn`. -/
lemma integrableOn_left_right_of_add {Ω : Set Point3} (hΩ : MeasurableSet Ω)
    {f g : Point3 → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict Ω))
    (hg_meas : AEStronglyMeasurable g (volume.restrict Ω))
    (hf0 : ∀ x ∈ Ω, 0 ≤ f x) (hg0 : ∀ x ∈ Ω, 0 ≤ g x)
    (hsum : IntegrableOn (fun x => f x + g x) Ω volume) :
    IntegrableOn f Ω volume ∧ IntegrableOn g Ω volume := by
  refine ⟨hsum.mono' hf_meas ?_, hsum.mono' hg_meas ?_⟩
  · filter_upwards [ae_restrict_mem hΩ] with x hx
    rw [Real.norm_of_nonneg (hf0 x hx)]
    linarith [hg0 x hx]
  · filter_upwards [ae_restrict_mem hΩ] with x hx
    rw [Real.norm_of_nonneg (hg0 x hx)]
    linarith [hf0 x hx]

/-! ### 6. Proposition 1(2): General Weighted Sturm–Picone Pair `(W, η)` -/

/-- Proposition 1(2) (`eq:master-general`): for any smooth approximating Sturm–Picone family
`(W_ε, η_ε)` obeying `-S_{η_ε}[W_ε] ≥ 0` and any `φ ≥ 0` with `Δφ ≥ 0`, `φ|_{Γ₀} = 0`,
`φ|_{Γ₁} ≤ V`, `∂_n φ|_{Γ_N} = 0`, both bulk integrals are integrable and satisfy
`(3/2) ∫_Ω W √φ Δφ + (4/3) ∫_Ω W η² ‖∇(φ^{3/4}/η)‖² ≤ anodeFlux * V^{3/2}`. -/
theorem prop_1_master_weighted (D : DiodeDomain) {V : ℝ} (hV : 0 < V)
    (S : SturmPiconeFamily D) {φ : Point3 → ℝ}
    (hcontOn_φ : ContinuousOn φ (closure D.Ω))
    (hcontDiff_φ : ContDiffOn ℝ 2 φ D.Ω)
    (hcontOn_grad_φ : ContinuousOn (grad3 φ) (closure D.Ω))
    (hφ_nonneg : ∀ x ∈ closure D.Ω, 0 ≤ φ x)
    (hlap_nonneg : ∀ x ∈ D.Ω, 0 ≤ laplacian3 φ x)
    (hφ_Γ₀ : ∀ x ∈ D.Γ₀, φ x = 0)
    (hφ_Γ₁_le : ∀ x ∈ D.Γ₁, φ x ≤ V)
    (hφ_ΓN : ∀ x ∈ D.ΓN, inner ℝ (grad3 φ x) (D.ν x) = 0)
    (hint_grad_φ_Γ₀ : IntegrableOn (fun x => inner ℝ (grad3 φ x) (D.ν x)) D.Γ₀ D.σ₀)
    (hint_lap_φ : IntegrableOn (laplacian3 φ) D.Ω volume)
    (hint_grad_sq_φ : IntegrableOn (fun x => ‖grad3 φ x‖ ^ 2) D.Ω volume) :
    IntegrableOn (fun x => S.W x * Real.sqrt (φ x) * laplacian3 φ x) D.Ω volume ∧
    IntegrableOn (fun x => S.W x * (S.η x) ^ 2 *
      ‖grad3 (fun y => (φ y) ^ ((3 : ℝ) / 4) / S.η y) x‖ ^ 2) D.Ω volume ∧
    (3 / 2 : ℝ) * (∫ x in D.Ω, S.W x * Real.sqrt (φ x) * laplacian3 φ x) +
      (4 / 3 : ℝ) * (∫ x in D.Ω, S.W x * (S.η x) ^ 2 *
        ‖grad3 (fun y => (φ y) ^ ((3 : ℝ) / 4) / S.η y) x‖ ^ 2) ≤
      S.anodeFlux * V ^ ((3 : ℝ) / 2) := by
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have h34 : ((1 / 2 : ℝ) + 1) / 2 = (3 : ℝ) / 4 := by norm_num
  have h32 : (1 / 2 : ℝ) + 1 = (3 : ℝ) / 2 := by norm_num
  have h43 : 4 * (1 / 2 : ℝ) / ((1 / 2 : ℝ) + 1) = (4 : ℝ) / 3 := by norm_num
  have hseq_tend : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1 : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun k => Set.mem_Ioi.mpr (by positivity))
  -- Step A: For each fixed ε > 0, pass δ = 1/(k+1) → 0 via Fatou
  have hstep_eps : ∀ ε > 0,
      IntegrableOn (fun x =>
        S.Wε ε x * ((3 / 2 : ℝ) * (φ x) ^ ((1 : ℝ) / 2) * laplacian3 φ x +
          (4 / 3 : ℝ) * (S.ηε ε x) ^ 2 *
            ‖grad3 (fun y => (φ y) ^ ((3 : ℝ) / 4) / S.ηε ε y) x‖ ^ 2)) D.Ω volume ∧
      ∫ x in D.Ω,
        S.Wε ε x * ((3 / 2 : ℝ) * (φ x) ^ ((1 : ℝ) / 2) * laplacian3 φ x +
          (4 / 3 : ℝ) * (S.ηε ε x) ^ 2 *
            ‖grad3 (fun y => (φ y) ^ ((3 : ℝ) / 4) / S.ηε ε y) x‖ ^ 2) ≤
        S.anodeFluxε ε * V ^ ((3 : ℝ) / 2) := by
    intro ε hε
    have hreg := master_reg_bound_delta D hV hp0 hp1
      hcontOn_φ hcontDiff_φ hcontOn_grad_φ hφ_nonneg hlap_nonneg hφ_Γ₀ hφ_Γ₁_le hφ_ΓN
      hint_grad_φ_Γ₀ hint_lap_φ hint_grad_sq_φ
      (S.contDiff_Wε ε hε) (S.contOn_Wε ε hε) (fun _ _ => rfl) (S.contOn_grad_Wε ε hε)
      (S.contDiff_ηε ε hε) (S.contOn_ηε ε hε) (fun _ _ => rfl) (S.contOn_grad_ηε ε hε)
      (S.Wε_nonneg ε hε) (fun x hx => lt_of_lt_of_le hε (S.ηε_ge_eps ε hε x hx))
      (S.Wε_Γ₁ ε hε) (S.grad_Wε_Γ₁_nonpos ε hε)
      (S.grad_Wε_ΓN ε hε) (S.grad_ηε_ΓN ε hε)
      (S.int_grad_Wε_Γ₀ ε hε) (S.int_grad_Wε_Γ₁ ε hε) (S.int_grad_ηε_Γ₀ ε hε)
      (fun x hx => by
        have hsp := S.sturm_picone_ineq ε hε x hx
        unfold sturmPiconeOp at hsp
        rwa [h43])
      (S.int_lap_Wε ε hε) (S.int_lap_ηε ε hε)
    rcases hreg with ⟨C_Γ₀_p, C_Γ₀, hC⟩
    have hflux_nonneg : 0 ≤ S.anodeFluxε ε := by
      rw [S.anodeFluxε_eq ε hε]
      have hle : ∫ x in D.Γ₁, inner ℝ (grad3 (S.Wε ε) x) (D.ν x) ∂D.σ₁ ≤ 0 :=
        setIntegral_nonpos D.measurableSet_Γ₁ (S.grad_Wε_Γ₁_nonpos ε hε)
      linarith
    have hfat := integrableOn_and_integral_le_of_tendsto_fatou D.isOpen_Ω.measurableSet
      (fn := fun k x =>
        S.Wε ε x * ((3 / 2 : ℝ) * (φ x) ^ ((1 : ℝ) / 2) * laplacian3 φ x +
          (4 / 3 : ℝ) * (S.ηε ε x) ^ 2 *
            ‖grad3 (fun y => (φ y + 1 / (k + 1 : ℝ)) ^ ((3 : ℝ) / 4) / S.ηε ε y) x‖ ^ 2))
      (f := fun x =>
        S.Wε ε x * ((3 / 2 : ℝ) * (φ x) ^ ((1 : ℝ) / 2) * laplacian3 φ x +
          (4 / 3 : ℝ) * (S.ηε ε x) ^ 2 *
            ‖grad3 (fun y => (φ y) ^ ((3 : ℝ) / 4) / S.ηε ε y) x‖ ^ 2))
      (Bn := fun k => (V + 1 / (k + 1 : ℝ)) ^ ((3 : ℝ) / 2) * S.anodeFluxε ε +
        (1 / (k + 1 : ℝ)) ^ ((1 : ℝ) / 2) * C_Γ₀_p +
        (1 / (k + 1 : ℝ)) ^ ((3 : ℝ) / 2) * C_Γ₀)
      (B := S.anodeFluxε ε * V ^ ((3 : ℝ) / 2))
      (fun k => by
        have hk := (hC (1 / (k + 1 : ℝ)) (by positivity)).1
        have h43' : (4 : ℝ) * (1 / 2) / (3 / 2) = 4 / 3 := by norm_num
        have h34' : (3 : ℝ) / 2 / 2 = 3 / 4 := by norm_num
        simpa only [h32, h43', h34'] using hk)
      (fun k x hx => by
        have hW0 := S.Wε_nonneg ε hε x (subset_closure hx)
        have hφ0 := hφ_nonneg x (subset_closure hx)
        have hlap0 := hlap_nonneg x hx
        positivity)
      (fun x hx => by
        have hW0 := S.Wε_nonneg ε hε x (subset_closure hx)
        have hφ0 := hφ_nonneg x (subset_closure hx)
        have hlap0 := hlap_nonneg x hx
        positivity)
      (fun x hx => by
        have hg := (tendsto_grad3_rpow_div D.isOpen_Ω hcontDiff_φ (S.contDiff_ηε ε hε)
          (fun y hy => hφ_nonneg y (subset_closure hy))
          (fun y hy => lt_of_lt_of_le hε (S.ηε_ge_eps ε hε y (subset_closure hy)))
          hp_pos hx).comp hseq_tend
        rw [h34] at hg
        exact tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hg)))
      (fun k => by
        have hk := (hC (1 / (k + 1 : ℝ)) (by positivity)).2
        rw [← S.anodeFluxε_eq ε hε] at hk
        have h43' : (4 : ℝ) * (1 / 2) / (3 / 2) = 4 / 3 := by norm_num
        have h34' : (3 : ℝ) / 2 / 2 = 3 / 4 := by norm_num
        simpa only [h32, h43', h34'] using hk)
      (by positivity)
      (by
        have h1 : Tendsto (fun k : ℕ => (V + 1 / (k + 1 : ℝ)) ^ ((3 : ℝ) / 2)) atTop
            (𝓝 ((V + 0) ^ ((3 : ℝ) / 2))) :=
          ((Real.continuous_rpow_const (by norm_num)).continuousAt.tendsto).comp
            (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
        have h1p : Tendsto (fun k : ℕ => (1 / (k + 1 : ℝ)) ^ ((1 : ℝ) / 2)) atTop
            (𝓝 ((0 : ℝ) ^ ((1 : ℝ) / 2))) :=
          ((Real.continuous_rpow_const (by norm_num)).continuousAt.tendsto).comp
            tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 : Tendsto (fun k : ℕ => (1 / (k + 1 : ℝ)) ^ ((3 : ℝ) / 2)) atTop
            (𝓝 ((0 : ℝ) ^ ((3 : ℝ) / 2))) :=
          ((Real.continuous_rpow_const (by norm_num)).continuousAt.tendsto).comp
            tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h1
        rw [Real.zero_rpow (by norm_num)] at h1p h2
        have hcomb := ((h1.mul_const (S.anodeFluxε ε)).add (h1p.mul_const C_Γ₀_p)).add
          (h2.mul_const C_Γ₀)
        simpa [mul_comm] using hcomb)
    exact hfat
  -- Step B: Pass ε = 1/(k+1) → 0 via Fatou
  have hflux_nonneg : 0 ≤ S.anodeFlux := by
    refine ge_of_tendsto (S.tendsto_anodeFlux.comp hseq_tend) (Eventually.of_forall fun k => ?_)
    have hε : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    dsimp only [Function.comp_apply]
    rw [S.anodeFluxε_eq _ hε]
    have hle : ∫ x in D.Γ₁, inner ℝ (grad3 (S.Wε (1 / (k + 1 : ℝ))) x) (D.ν x) ∂D.σ₁ ≤ 0 :=
      setIntegral_nonpos D.measurableSet_Γ₁ (S.grad_Wε_Γ₁_nonpos _ hε)
    linarith
  have hfat_eps := integrableOn_and_integral_le_of_tendsto_fatou D.isOpen_Ω.measurableSet
    (fn := fun k x =>
      S.Wε (1 / (k + 1 : ℝ)) x * ((3 / 2 : ℝ) * (φ x) ^ ((1 : ℝ) / 2) * laplacian3 φ x +
        (4 / 3 : ℝ) * (S.ηε (1 / (k + 1 : ℝ)) x) ^ 2 *
          ‖grad3 (fun y => (φ y) ^ ((3 : ℝ) / 4) / S.ηε (1 / (k + 1 : ℝ)) y) x‖ ^ 2))
    (f := fun x =>
      S.W x * ((3 / 2 : ℝ) * (φ x) ^ ((1 : ℝ) / 2) * laplacian3 φ x +
        (4 / 3 : ℝ) * (S.η x) ^ 2 *
          ‖grad3 (fun y => (φ y) ^ ((3 : ℝ) / 4) / S.η y) x‖ ^ 2))
    (Bn := fun k => S.anodeFluxε (1 / (k + 1 : ℝ)) * V ^ ((3 : ℝ) / 2))
    (B := S.anodeFlux * V ^ ((3 : ℝ) / 2))
    (fun k => (hstep_eps (1 / (k + 1 : ℝ)) (by positivity)).1)
    (fun k x hx => by
      have hε : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      have hW0 := S.Wε_nonneg _ hε x (subset_closure hx)
      have hφ0 := hφ_nonneg x (subset_closure hx)
      have hlap0 := hlap_nonneg x hx
      positivity)
    (fun x hx => by
      have hW0 := S.W_nonneg x hx
      have hφ0 := hφ_nonneg x (subset_closure hx)
      have hlap0 := hlap_nonneg x hx
      positivity)
    (fun x hx => by
      have hWlim := (S.tendsto_Wε x hx).comp hseq_tend
      have hηlim := (S.tendsto_ηε x hx).comp hseq_tend
      have hglim := (tendsto_grad3_rpow_div_eta D.isOpen_Ω hcontDiff_φ
        (fun y hy => hφ_nonneg y (subset_closure hy)) S.contDiff_η S.η_pos
        S.contDiff_ηε (fun ε hε y hy => lt_of_lt_of_le hε (S.ηε_ge_eps ε hε y (subset_closure hy)))
        S.tendsto_ηε S.tendsto_grad_ηε hp_pos hx).comp hseq_tend
      rw [h34] at hglim
      exact hWlim.mul (tendsto_const_nhds.add ((tendsto_const_nhds.mul (hηlim.pow 2)).mul hglim)))
    (fun k => (hstep_eps (1 / (k + 1 : ℝ)) (by positivity)).2)
    (by positivity)
    ((S.tendsto_anodeFlux.comp hseq_tend).mul_const _)
  -- Split into the two nonnegative summands and rewrite `(φ x)^(1/2) = Real.sqrt (φ x)`
  have hsum_eq : (fun x =>
      S.W x * ((3 / 2 : ℝ) * (φ x) ^ ((1 : ℝ) / 2) * laplacian3 φ x +
        (4 / 3 : ℝ) * (S.η x) ^ 2 *
          ‖grad3 (fun y => (φ y) ^ ((3 : ℝ) / 4) / S.η y) x‖ ^ 2)) =
      fun x =>
        (3 / 2 : ℝ) * (S.W x * Real.sqrt (φ x) * laplacian3 φ x) +
        (4 / 3 : ℝ) * (S.W x * (S.η x) ^ 2 *
          ‖grad3 (fun y => (φ y) ^ ((3 : ℝ) / 4) / S.η y) x‖ ^ 2) := by
    ext x; rw [← Real.sqrt_eq_rpow]; ring
  rw [hsum_eq] at hfat_eps
  have hmeas1 : AEStronglyMeasurable
      (fun x => (3 / 2 : ℝ) * (S.W x * Real.sqrt (φ x) * laplacian3 φ x))
      (volume.restrict D.Ω) := by
    have hc1 : ContinuousOn (fun x => (3 / 2 : ℝ) * (S.W x * Real.sqrt (φ x))) D.Ω :=
      continuousOn_const.mul ((S.contDiff_W.continuousOn).mul
        ((hcontOn_φ.mono subset_closure).sqrt))
    have h1 := (hc1.aestronglyMeasurable D.isOpen_Ω.measurableSet).mul hint_lap_φ.aestronglyMeasurable
    refine h1.congr ?_
    filter_upwards with x; dsimp only [Pi.mul_apply]; ring
  have hmeas2 : AEStronglyMeasurable
      (fun x => (4 / 3 : ℝ) * (S.W x * (S.η x) ^ 2 *
        ‖grad3 (fun y => (φ y) ^ ((3 : ℝ) / 4) / S.η y) x‖ ^ 2))
      (volume.restrict D.Ω) := by
    have hsub := hfat_eps.1.aestronglyMeasurable.sub hmeas1
    refine hsub.congr ?_
    filter_upwards with x; dsimp only [Pi.sub_apply]; ring
  have ⟨hInt1_scaled, hInt2_scaled⟩ := integrableOn_left_right_of_add D.isOpen_Ω.measurableSet
    hmeas1 hmeas2
    (fun x hx => by have := S.W_nonneg x hx; have := hlap_nonneg x hx; positivity)
    (fun x hx => by have := S.W_nonneg x hx; positivity)
    hfat_eps.1
  have hInt1 : IntegrableOn (fun x => S.W x * Real.sqrt (φ x) * laplacian3 φ x) D.Ω volume :=
    IntegrableOn.congr_fun (hInt1_scaled.const_mul ((2 : ℝ) / 3))
      (fun x _ => by ring) D.isOpen_Ω.measurableSet
  have hInt2 : IntegrableOn (fun x => S.W x * (S.η x) ^ 2 *
      ‖grad3 (fun y => (φ y) ^ ((3 : ℝ) / 4) / S.η y) x‖ ^ 2) D.Ω volume :=
    IntegrableOn.congr_fun (hInt2_scaled.const_mul ((3 : ℝ) / 4))
      (fun x _ => by ring) D.isOpen_Ω.measurableSet
  refine ⟨hInt1, hInt2, ?_⟩
  have hsplit := hfat_eps.2
  rw [integral_add hInt1_scaled hInt2_scaled, integral_const_mul, integral_const_mul] at hsplit
  exact hsplit

/-! ### 7. Appendix A.1 Smooth Concave Cutoff and Proposition 1(1) (`p ∈ [0, 1)`) -/

/-- Smooth `C²` concave cathode cutoff: `1 - (1 - t / τ)³` on `(-∞, τ]` and `1` on `[τ, ∞)`. -/
noncomputable def chiCut (τ t : ℝ) : ℝ :=
  if t ≤ τ then 1 - (1 - t / τ) ^ 3 else 1

/-- First derivative of `chiCut τ`: `(3 / τ) (1 - t / τ)²` on `(-∞, τ]` and `0` on `[τ, ∞)`. -/
noncomputable def chiCut' (τ t : ℝ) : ℝ :=
  if t ≤ τ then (3 / τ) * (1 - t / τ) ^ 2 else 0

/-- Second derivative of `chiCut τ`: `-(6 / τ²) (1 - t / τ)` on `(-∞, τ]` and `0` on `[τ, ∞)`. -/
noncomputable def chiCut'' (τ t : ℝ) : ℝ :=
  if t ≤ τ then -(6 / τ ^ 2) * (1 - t / τ) else 0

lemma chiCut_zero {τ : ℝ} (hτ : 0 < τ) : chiCut τ 0 = 0 := by
  simp [chiCut, hτ.le]

lemma chiCut_of_ge {τ t : ℝ} (hτ : 0 < τ) (ht : τ ≤ t) : chiCut τ t = 1 := by
  unfold chiCut
  split_ifs with h
  · have hEq : t = τ := le_antisymm h ht
    rw [hEq, div_self hτ.ne']; ring
  · rfl

lemma chiCut_mem_Icc {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) : 0 ≤ chiCut τ t ∧ chiCut τ t ≤ 1 := by
  unfold chiCut
  split_ifs with h
  · have h1 : 0 ≤ t / τ := div_nonneg ht hτ.le
    have h2 : t / τ ≤ 1 := (div_le_one hτ).mpr h
    have h3 : 0 ≤ 1 - t / τ := by linarith
    have h4 : 1 - t / τ ≤ 1 := by linarith
    have h5 : 0 ≤ (1 - t / τ) ^ 3 := pow_nonneg h3 3
    have h6 : (1 - t / τ) ^ 3 ≤ 1 := by
      calc (1 - t / τ) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ h3 h4 3
        _ = 1 := one_pow 3
    constructor <;> linarith
  · exact ⟨zero_le_one, le_rfl⟩

lemma chiCut'_nonneg {τ : ℝ} (hτ : 0 < τ) (t : ℝ) : 0 ≤ chiCut' τ t := by
  unfold chiCut'
  split_ifs
  · positivity
  · exact le_rfl

lemma chiCut'_of_ge {τ t : ℝ} (hτ : 0 < τ) (ht : τ ≤ t) : chiCut' τ t = 0 := by
  unfold chiCut'
  split_ifs with h
  · have hEq : t = τ := le_antisymm h ht
    subst hEq; simp [div_self hτ.ne']
  · rfl

lemma chiCut'_le {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) : chiCut' τ t ≤ 3 / τ := by
  unfold chiCut'
  split_ifs with h
  · have h1 : 0 ≤ 1 - t / τ := by have := (div_le_one hτ).mpr h; linarith
    have h2 : 1 - t / τ ≤ 1 := by have := div_nonneg ht hτ.le; linarith
    have h3 : (1 - t / τ) ^ 2 ≤ 1 := by
      calc (1 - t / τ) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ h1 h2 2
        _ = 1 := one_pow 2
    nlinarith [div_pos (show (0 : ℝ) < 3 by norm_num) hτ]
  · positivity

lemma chiCut''_nonpos {τ t : ℝ} (hτ : 0 < τ) : chiCut'' τ t ≤ 0 := by
  unfold chiCut''
  split_ifs with h
  · have h1 : 0 ≤ 1 - t / τ := by have := (div_le_one hτ).mpr h; linarith
    have h2 : 0 ≤ 6 / τ ^ 2 := by positivity
    nlinarith
  · exact le_rfl

lemma hasDerivAt_chiCut {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    HasDerivAt (chiCut τ) (chiCut' τ t) t := by
  have hpoly : ∀ s : ℝ,
      HasDerivAt (fun x => 1 - (1 - x / τ) ^ 3) ((3 / τ) * (1 - s / τ) ^ 2) s := by
    intro s
    have h1 : HasDerivAt (fun x => 1 - x / τ) (-(1 / τ)) s := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x / τ) (0 - 1 / τ) s :=
        (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).div_const τ)
      simpa using hsub
    have h2 : HasDerivAt (fun x => (1 - x / τ) ^ 3)
        (3 * (1 - s / τ) ^ 2 * (-(1 / τ))) s := by
      have hp : HasDerivAt (fun x : ℝ => (1 - x / τ) ^ 3)
          (((3 : ℕ) : ℝ) * (1 - s / τ) ^ (3 - 1) * (-(1 / τ))) s := h1.pow 3
      convert hp using 1
    have h3 : HasDerivAt (fun x : ℝ => 1 - (1 - x / τ) ^ 3)
        (0 - 3 * (1 - s / τ) ^ 2 * (-(1 / τ))) s := (hasDerivAt_const s (1 : ℝ)).sub h2
    convert h3 using 1; ring
  rcases lt_trichotomy t τ with hlt | hEq | hgt
  · have heq : chiCut τ =ᶠ[𝓝 t] fun x => 1 - (1 - x / τ) ^ 3 := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      simp [chiCut, (Set.mem_Iio.mp hx).le]
    simpa [chiCut', hlt.le] using (hpoly t).congr_of_eventuallyEq heq
  · rw [hEq]
    have hval : chiCut' τ τ = 0 := chiCut'_of_ge hτ le_rfl
    rw [hval, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := τ)]
    refine HasDerivWithinAt.union ?_ ?_
    · have h1 : HasDerivWithinAt (fun x => 1 - (1 - x / τ) ^ 3) 0 (Set.Iic τ) τ := by
        have hp := (hpoly τ).hasDerivWithinAt (s := Set.Iic τ)
        rwa [div_self hτ.ne', sub_self, zero_pow (by norm_num), mul_zero] at hp
      exact h1.congr (fun x hx => by simp [chiCut, Set.mem_Iic.mp hx])
        (by simp [chiCut, div_self hτ.ne'])
    · have h2 : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) 0 (Set.Ici τ) τ :=
        hasDerivWithinAt_const τ (Set.Ici τ) 1
      exact h2.congr (fun x hx => chiCut_of_ge hτ (Set.mem_Ici.mp hx)) (chiCut_of_ge hτ le_rfl)
  · have heq : chiCut τ =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      exact chiCut_of_ge hτ (Set.mem_Ioi.mp hx).le
    simpa [chiCut', not_le.mpr hgt] using (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq heq

lemma hasDerivAt_chiCut' {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    HasDerivAt (chiCut' τ) (chiCut'' τ t) t := by
  have hpoly : ∀ s : ℝ,
      HasDerivAt (fun x => (3 / τ) * (1 - x / τ) ^ 2) (-(6 / τ ^ 2) * (1 - s / τ)) s := by
    intro s
    have h1 : HasDerivAt (fun x => 1 - x / τ) (-(1 / τ)) s := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x / τ) (0 - 1 / τ) s :=
        (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).div_const τ)
      simpa using hsub
    have h2 : HasDerivAt (fun x => (1 - x / τ) ^ 2) (2 * (1 - s / τ) ^ 1 * (-(1 / τ))) s := by
      have hp : HasDerivAt (fun x : ℝ => (1 - x / τ) ^ 2)
          (((2 : ℕ) : ℝ) * (1 - s / τ) ^ (2 - 1) * (-(1 / τ))) s := h1.pow 2
      convert hp using 1
    have h3 : HasDerivAt (fun x : ℝ => (3 / τ) * (1 - x / τ) ^ 2)
        ((3 / τ) * (2 * (1 - s / τ) ^ 1 * (-(1 / τ)))) s := h2.const_mul (3 / τ)
    convert h3 using 1; ring
  rcases lt_trichotomy t τ with hlt | hEq | hgt
  · have heq : chiCut' τ =ᶠ[𝓝 t] fun x => (3 / τ) * (1 - x / τ) ^ 2 := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      simp [chiCut', (Set.mem_Iio.mp hx).le]
    simpa [chiCut'', hlt.le] using (hpoly t).congr_of_eventuallyEq heq
  · rw [hEq]
    have hval : chiCut'' τ τ = 0 := by simp [chiCut'', div_self hτ.ne']
    rw [hval, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := τ)]
    refine HasDerivWithinAt.union ?_ ?_
    · have h1 : HasDerivWithinAt (fun x => (3 / τ) * (1 - x / τ) ^ 2) 0 (Set.Iic τ) τ := by
        have hp := (hpoly τ).hasDerivWithinAt (s := Set.Iic τ)
        rwa [div_self hτ.ne', sub_self, mul_zero] at hp
      exact h1.congr (fun x hx => by simp [chiCut', Set.mem_Iic.mp hx])
        (by simp [chiCut', div_self hτ.ne'])
    · have h2 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Set.Ici τ) τ :=
        hasDerivWithinAt_const τ (Set.Ici τ) 0
      exact h2.congr (fun x hx => chiCut'_of_ge hτ (Set.mem_Ici.mp hx)) (chiCut'_of_ge hτ le_rfl)
  · have heq : chiCut' τ =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      exact chiCut'_of_ge hτ (Set.mem_Ioi.mp hx).le
    simpa [chiCut'', not_le.mpr hgt] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq

lemma continuous_chiCut'' {τ : ℝ} (hτ : 0 < τ) : Continuous (chiCut'' τ) := by
  unfold chiCut''
  refine continuous_if_le continuous_id continuous_const ?_ continuousOn_const fun t ht => ?_
  · exact (continuous_const.mul (continuous_const.sub (continuous_id.div_const τ))).continuousOn
  · simp [ht, div_self hτ.ne']

lemma contDiff_chiCut' {τ : ℝ} (hτ : 0 < τ) : ContDiff ℝ 1 (chiCut' τ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_chiCut' hτ t).differentiableAt, ?_⟩
  have heq : deriv (chiCut' τ) = chiCut'' τ := funext fun t => (hasDerivAt_chiCut' hτ t).deriv
  rw [heq]
  exact continuous_chiCut'' hτ

lemma contDiff_chiCut {τ : ℝ} (hτ : 0 < τ) : ContDiff ℝ 2 (chiCut τ) := by
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_chiCut hτ t).differentiableAt, fun h => by simp at h, ?_⟩
  have heq : deriv (chiCut τ) = chiCut' τ := funext fun t => (hasDerivAt_chiCut hτ t).deriv
  rw [heq]
  exact contDiff_chiCut' hτ

/-- Vacuum Dirichlet energy identity `∫_Ω ‖∇h‖² = C_vac / ε₀` (from Gauss–Green on `h ∇h`). -/
lemma vacuum_dirichlet_energy (D : DiodeDomain) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (H : VacuumPotential D ε₀) :
    ∫ x in D.Ω, ‖grad3 H.h x‖ ^ 2 = H.Cvac / ε₀ := by
  let G : Point3 → Point3 := fun y => H.h y • grad3 H.h y
  have hG_cd : ContDiffOn ℝ 1 G D.Ω :=
    (H.contDiff_h.of_le (by norm_num)).smul (contDiffOn_grad3 D.isOpen_Ω H.contDiff_h)
  have hG_cont : ContinuousOn G (closure D.Ω) := H.contOn_h.smul H.contOn_grad_h
  have hdiv : ∀ x ∈ D.Ω, div3 G x = ‖grad3 H.h x‖ ^ 2 := fun x hx => by
    have hdh := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) H.contDiff_h hx
    have hdg := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide)
      (contDiffOn_grad3 D.isOpen_Ω H.contDiff_h) hx
    rw [div3_smul hdh hdg, div3_grad3, H.harmonic_h x hx, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  have hInt_norm : IntegrableOn (fun x => ‖grad3 H.h x‖ ^ 2) D.Ω volume :=
    ((H.contOn_grad_h.norm.pow 2).integrableOn_compact D.isCompact_closure_Ω).mono_set
      subset_closure
  have hInt_div : IntegrableOn (div3 G) D.Ω volume :=
    hInt_norm.congr_fun (fun x hx => (hdiv x hx).symm) D.isOpen_Ω.measurableSet
  have hΓ₀ : ∀ x ∈ D.Γ₀, inner ℝ (G x) (D.ν x) = 0 := fun x hx => by
    simp only [G, H.h_Γ₀ x hx, zero_smul, inner_zero_left]
  have hΓ₁ : ∀ x ∈ D.Γ₁, inner ℝ (G x) (D.ν x) = inner ℝ (grad3 H.h x) (D.ν x) := fun x hx => by
    simp only [G, H.h_Γ₁ x hx, one_smul]
  have hΓN : ∀ x ∈ D.ΓN, inner ℝ (G x) (D.ν x) = 0 := fun x hx => by
    simp only [G, inner_smul_left, conj_trivial, H.h_ΓN x hx, mul_zero]
  have hgreen := D.gauss_green G hG_cd hG_cont hInt_div
    ((integrableOn_zero (μ := D.σ₀) (s := D.Γ₀)).congr_fun (fun x hx => (hΓ₀ x hx).symm)
      D.measurableSet_Γ₀)
    (H.int_grad_h_Γ₁.congr_fun (fun x hx => (hΓ₁ x hx).symm) D.measurableSet_Γ₁)
    ((integrableOn_zero (μ := D.σN) (s := D.ΓN)).congr_fun (fun x hx => (hΓN x hx).symm)
      D.measurableSet_ΓN)
  rw [setIntegral_congr_fun D.isOpen_Ω.measurableSet hdiv,
    setIntegral_congr_fun D.measurableSet_Γ₀ hΓ₀,
    setIntegral_congr_fun D.measurableSet_Γ₁ hΓ₁,
    setIntegral_congr_fun D.measurableSet_ΓN hΓN] at hgreen
  simp only [integral_zero, zero_add, add_zero] at hgreen
  rw [hgreen, H.Cvac_eq]
  field_simp [hε₀.ne']

/-- Appendix A.1 cathode-layer energy identity: `∫_Ω χ_τ'(h) ‖∇h‖² = C_vac / ε₀`. -/
lemma cathode_layer_energy (D : DiodeDomain) {ε₀ τ : ℝ} (hε₀ : 0 < ε₀)
    (H : VacuumPotential D ε₀) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    ∫ x in D.Ω, chiCut' τ (H.h x) * ‖grad3 H.h x‖ ^ 2 = H.Cvac / ε₀ := by
  let G : Point3 → Point3 := fun y => (chiCut τ (H.h y) - H.h y) • grad3 H.h y
  have hG_cd : ContDiffOn ℝ 1 G D.Ω :=
    ((((contDiff_chiCut hτ0).contDiffOn.of_le (by norm_num)).comp
      (H.contDiff_h.of_le (by norm_num)) (Set.mapsTo_univ _ _)).sub
      (H.contDiff_h.of_le (by norm_num))).smul (contDiffOn_grad3 D.isOpen_Ω H.contDiff_h)
  have hG_cont : ContinuousOn G (closure D.Ω) :=
    (((contDiff_chiCut hτ0).continuous.comp_continuousOn H.contOn_h).sub H.contOn_h).smul
      H.contOn_grad_h
  have hdiv : ∀ x ∈ D.Ω, div3 G x = (chiCut' τ (H.h x) - 1) * ‖grad3 H.h x‖ ^ 2 := fun x hx => by
    have hdh := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) H.contDiff_h hx
    have hdg := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide)
      (contDiffOn_grad3 D.isOpen_Ω H.contDiff_h) hx
    have hdiff_c : DifferentiableAt ℝ (fun y => chiCut τ (H.h y)) x :=
      (hasDerivAt_chiCut hτ0 (H.h x)).differentiableAt.comp x hdh
    have hdiff_sub : DifferentiableAt ℝ (fun y => chiCut τ (H.h y) - H.h y) x := hdiff_c.sub hdh
    rw [div3_smul hdiff_sub hdg, div3_grad3, H.harmonic_h x hx, mul_zero, add_zero,
      grad3_sub _ _ hdiff_c hdh, grad3_comp_real (hasDerivAt_chiCut hτ0 (H.h x)) hdh,
      inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    ring
  have hInt1 : IntegrableOn (fun x => chiCut' τ (H.h x) * ‖grad3 H.h x‖ ^ 2) D.Ω volume :=
    ((((contDiff_chiCut' hτ0).continuous.comp_continuousOn H.contOn_h).mul
      (H.contOn_grad_h.norm.pow 2)).integrableOn_compact D.isCompact_closure_Ω).mono_set
      subset_closure
  have hInt2 : IntegrableOn (fun x => ‖grad3 H.h x‖ ^ 2) D.Ω volume :=
    ((H.contOn_grad_h.norm.pow 2).integrableOn_compact D.isCompact_closure_Ω).mono_set
      subset_closure
  have hInt_div : IntegrableOn (div3 G) D.Ω volume :=
    (hInt1.sub hInt2).congr_fun (fun x hx => by
      dsimp only [Pi.sub_apply]; rw [hdiv x hx]; ring) D.isOpen_Ω.measurableSet
  have hΓ₀ : ∀ x ∈ D.Γ₀, inner ℝ (G x) (D.ν x) = 0 := fun x hx => by
    simp only [G, H.h_Γ₀ x hx, chiCut_zero hτ0, sub_self, zero_smul, inner_zero_left]
  have hΓ₁ : ∀ x ∈ D.Γ₁, inner ℝ (G x) (D.ν x) = 0 := fun x hx => by
    simp only [G, H.h_Γ₁ x hx, chiCut_of_ge hτ0 hτ1, sub_self, zero_smul, inner_zero_left]
  have hΓN : ∀ x ∈ D.ΓN, inner ℝ (G x) (D.ν x) = 0 := fun x hx => by
    simp only [G, inner_smul_left, conj_trivial, H.h_ΓN x hx, mul_zero]
  have hgreen := D.gauss_green G hG_cd hG_cont hInt_div
    ((integrableOn_zero (μ := D.σ₀) (s := D.Γ₀)).congr_fun (fun x hx => (hΓ₀ x hx).symm)
      D.measurableSet_Γ₀)
    ((integrableOn_zero (μ := D.σ₁) (s := D.Γ₁)).congr_fun (fun x hx => (hΓ₁ x hx).symm)
      D.measurableSet_Γ₁)
    ((integrableOn_zero (μ := D.σN) (s := D.ΓN)).congr_fun (fun x hx => (hΓN x hx).symm)
      D.measurableSet_ΓN)
  have hdiv' : ∀ x ∈ D.Ω, div3 G x =
      chiCut' τ (H.h x) * ‖grad3 H.h x‖ ^ 2 - ‖grad3 H.h x‖ ^ 2 := fun x hx => by
    rw [hdiv x hx]; ring
  rw [setIntegral_congr_fun D.isOpen_Ω.measurableSet hdiv',
    setIntegral_congr_fun D.measurableSet_Γ₀ hΓ₀,
    setIntegral_congr_fun D.measurableSet_Γ₁ hΓ₁,
    setIntegral_congr_fun D.measurableSet_ΓN hΓN] at hgreen
  simp only [integral_zero, add_zero] at hgreen
  have hsub : ∫ x in D.Ω, (chiCut' τ (H.h x) * ‖grad3 H.h x‖ ^ 2 - ‖grad3 H.h x‖ ^ 2) =
      (∫ x in D.Ω, chiCut' τ (H.h x) * ‖grad3 H.h x‖ ^ 2) - ∫ x in D.Ω, ‖grad3 H.h x‖ ^ 2 :=
    integral_sub hInt1 hInt2
  rw [← vacuum_dirichlet_energy D hε₀ H]
  linarith [hgreen, hsub]

/-- Appendix A.1 anode-layer energy identity: `∫_Ω χ_σ'(1 - h) ‖∇h‖² = C_vac / ε₀`. -/
lemma anode_layer_energy (D : DiodeDomain) {ε₀ σ : ℝ} (hε₀ : 0 < ε₀)
    (H : VacuumPotential D ε₀) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    ∫ x in D.Ω, chiCut' σ (1 - H.h x) * ‖grad3 H.h x‖ ^ 2 = H.Cvac / ε₀ := by
  let G : Point3 → Point3 := fun y => (H.h y + chiCut σ (1 - H.h y) - 1) • grad3 H.h y
  have h1mh_cd : ContDiffOn ℝ 1 (fun y => 1 - H.h y) D.Ω :=
    contDiffOn_const.sub (H.contDiff_h.of_le (by norm_num))
  have hG_cd : ContDiffOn ℝ 1 G D.Ω :=
    (((H.contDiff_h.of_le (by norm_num)).add
      (((contDiff_chiCut hσ0).contDiffOn.of_le (by norm_num)).comp
        h1mh_cd (Set.mapsTo_univ _ _))).sub contDiffOn_const).smul
      (contDiffOn_grad3 D.isOpen_Ω H.contDiff_h)
  have hG_cont : ContinuousOn G (closure D.Ω) :=
    ((H.contOn_h.add ((contDiff_chiCut hσ0).continuous.comp_continuousOn
      (continuousOn_const.sub H.contOn_h))).sub continuousOn_const).smul H.contOn_grad_h
  have hdiv : ∀ x ∈ D.Ω, div3 G x = (1 - chiCut' σ (1 - H.h x)) * ‖grad3 H.h x‖ ^ 2 := fun x hx => by
    have hdh := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) H.contDiff_h hx
    have hdg := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide)
      (contDiffOn_grad3 D.isOpen_Ω H.contDiff_h) hx
    have hd_comp : HasDerivAt (fun t : ℝ => chiCut σ (1 - t)) (-chiCut' σ (1 - H.h x)) (H.h x) := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) (H.h x) := by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) (H.h x) :=
          (hasDerivAt_const (H.h x) (1 : ℝ)).sub (hasDerivAt_id (H.h x))
        simpa using hsub
      have h2 : HasDerivAt (fun t : ℝ => chiCut σ (1 - t))
          (chiCut' σ (1 - H.h x) * (-1)) (H.h x) :=
        (hasDerivAt_chiCut hσ0 (1 - H.h x)).comp (H.h x) h1
      simpa using h2
    have hdiff_c : DifferentiableAt ℝ (fun y => chiCut σ (1 - H.h y)) x :=
      hd_comp.differentiableAt.comp x hdh
    have hdiff_add : DifferentiableAt ℝ (fun y => H.h y + chiCut σ (1 - H.h y)) x := hdh.add hdiff_c
    have hdiff_all : DifferentiableAt ℝ (fun y => H.h y + chiCut σ (1 - H.h y) - 1) x :=
      hdiff_add.sub (differentiableAt_const 1)
    have hgrad_all : grad3 (fun y => H.h y + chiCut σ (1 - H.h y) - 1) x =
        (1 - chiCut' σ (1 - H.h x)) • grad3 H.h x := by
      have h1 : grad3 (fun y => H.h y + chiCut σ (1 - H.h y) - 1) x =
          grad3 (fun y => H.h y + chiCut σ (1 - H.h y)) x := by
        ext i; simp only [grad3_apply]
        have heq : (fun y => H.h y + chiCut σ (1 - H.h y) - 1) =
            fun y => (H.h y + chiCut σ (1 - H.h y)) + (-1) := by ext y; ring
        rw [heq, partial3_add_const i _ (-1) hdiff_add]
      rw [h1]
      ext i
      simp only [grad3_apply, PiLp.smul_apply, smul_eq_mul]
      rw [partial3_add i _ _ hdh hdiff_c, partial3_comp_real i hd_comp hdh]
      ring
    rw [div3_smul hdiff_all hdg, div3_grad3,
      H.harmonic_h x hx, mul_zero, add_zero, hgrad_all, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq]
  have hInt1 : IntegrableOn (fun x => chiCut' σ (1 - H.h x) * ‖grad3 H.h x‖ ^ 2) D.Ω volume :=
    ((((contDiff_chiCut' hσ0).continuous.comp_continuousOn
      (continuousOn_const.sub H.contOn_h)).mul
      (H.contOn_grad_h.norm.pow 2)).integrableOn_compact D.isCompact_closure_Ω).mono_set
      subset_closure
  have hInt2 : IntegrableOn (fun x => ‖grad3 H.h x‖ ^ 2) D.Ω volume :=
    ((H.contOn_grad_h.norm.pow 2).integrableOn_compact D.isCompact_closure_Ω).mono_set
      subset_closure
  have hInt_div : IntegrableOn (div3 G) D.Ω volume :=
    (hInt2.sub hInt1).congr_fun (fun x hx => by
      dsimp only [Pi.sub_apply]; rw [hdiv x hx]; ring) D.isOpen_Ω.measurableSet
  have hΓ₀ : ∀ x ∈ D.Γ₀, inner ℝ (G x) (D.ν x) = 0 := fun x hx => by
    simp only [G, H.h_Γ₀ x hx, sub_zero, chiCut_of_ge hσ0 hσ1, zero_add, sub_self, zero_smul,
      inner_zero_left]
  have hΓ₁ : ∀ x ∈ D.Γ₁, inner ℝ (G x) (D.ν x) = 0 := fun x hx => by
    simp only [G, H.h_Γ₁ x hx, sub_self, chiCut_zero hσ0, add_zero, sub_self, zero_smul,
      inner_zero_left]
  have hΓN : ∀ x ∈ D.ΓN, inner ℝ (G x) (D.ν x) = 0 := fun x hx => by
    simp only [G, inner_smul_left, conj_trivial, H.h_ΓN x hx, mul_zero]
  have hgreen := D.gauss_green G hG_cd hG_cont hInt_div
    ((integrableOn_zero (μ := D.σ₀) (s := D.Γ₀)).congr_fun (fun x hx => (hΓ₀ x hx).symm)
      D.measurableSet_Γ₀)
    ((integrableOn_zero (μ := D.σ₁) (s := D.Γ₁)).congr_fun (fun x hx => (hΓ₁ x hx).symm)
      D.measurableSet_Γ₁)
    ((integrableOn_zero (μ := D.σN) (s := D.ΓN)).congr_fun (fun x hx => (hΓN x hx).symm)
      D.measurableSet_ΓN)
  have hdiv' : ∀ x ∈ D.Ω, div3 G x =
      ‖grad3 H.h x‖ ^ 2 - chiCut' σ (1 - H.h x) * ‖grad3 H.h x‖ ^ 2 := fun x hx => by
    rw [hdiv x hx]; ring
  rw [setIntegral_congr_fun D.isOpen_Ω.measurableSet hdiv',
    setIntegral_congr_fun D.measurableSet_Γ₀ hΓ₀,
    setIntegral_congr_fun D.measurableSet_Γ₁ hΓ₁,
    setIntegral_congr_fun D.measurableSet_ΓN hΓN] at hgreen
  simp only [integral_zero, add_zero] at hgreen
  have hsub : ∫ x in D.Ω, (‖grad3 H.h x‖ ^ 2 - chiCut' σ (1 - H.h x) * ‖grad3 H.h x‖ ^ 2) =
      (∫ x in D.Ω, ‖grad3 H.h x‖ ^ 2) - ∫ x in D.Ω, chiCut' σ (1 - H.h x) * ‖grad3 H.h x‖ ^ 2 :=
    integral_sub hInt2 hInt1
  rw [← vacuum_dirichlet_energy D hε₀ H]
  linarith [hgreen, hsub]

/-- Appendix A.1(i). A cathode layer integral inequality without a pointwise sign on `∂_n φ`.
Under the stated smoothness and boundary conditions, for `δ > 0`, `p ≥ 0` and `0 < τ ≤ 1`,
`0 ≤ ∫_Ω χ_τ'(h) (p + 1) (φ + δ)^p ⟨∇φ, ∇h⟩`. -/
lemma cathode_normal_sign_cutoff (D : DiodeDomain) {ε₀ p δ τ : ℝ}
    (H : VacuumPotential D ε₀) {φ : Point3 → ℝ}
    (hcontOn_φ : ContinuousOn φ (closure D.Ω))
    (hcontDiff_φ : ContDiffOn ℝ 2 φ D.Ω)
    (hcontOn_grad_φ : ContinuousOn (grad3 φ) (closure D.Ω))
    (hφ_nonneg : ∀ x ∈ closure D.Ω, 0 ≤ φ x)
    (hφ_Γ₀ : ∀ x ∈ D.Γ₀, φ x = 0)
    (hp0 : 0 ≤ p) (hδ : 0 < δ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    0 ≤ ∫ x in D.Ω, chiCut' τ (H.h x) * ((p + 1) * (φ x + δ) ^ p) *
      inner ℝ (grad3 φ x) (grad3 H.h x) := by
  have hpos_cl : ∀ x ∈ closure D.Ω, 0 < φ x + δ := fun x hx => by linarith [hφ_nonneg x hx]
  let u : Point3 → ℝ := fun y => (φ y + δ) ^ (p + 1) - δ ^ (p + 1)
  let K : Point3 → Point3 := fun y => (u y * chiCut' τ (H.h y)) • grad3 H.h y
  have hu_cd : ContDiffOn ℝ 1 u D.Ω :=
    (((hcontDiff_φ.of_le (by norm_num)).add contDiffOn_const).rpow_const_of_ne
      (fun y hy => (hpos_cl y (subset_closure hy)).ne')).sub contDiffOn_const
  have hu_cont : ContinuousOn u (closure D.Ω) :=
    ((hcontOn_φ.add continuousOn_const).rpow_const
      (fun y hy => Or.inl (hpos_cl y hy).ne')).sub continuousOn_const
  have hK_cd : ContDiffOn ℝ 1 K D.Ω :=
    (hu_cd.mul ((contDiff_chiCut' hτ0).contDiffOn.comp (H.contDiff_h.of_le (by norm_num))
      (Set.mapsTo_univ _ _))).smul (contDiffOn_grad3 D.isOpen_Ω H.contDiff_h)
  have hK_cont : ContinuousOn K (closure D.Ω) :=
    (hu_cont.mul ((contDiff_chiCut' hτ0).continuous.comp_continuousOn H.contOn_h)).smul
      H.contOn_grad_h
  have hdiv : ∀ x ∈ D.Ω, div3 K x =
      chiCut' τ (H.h x) * ((p + 1) * (φ x + δ) ^ p) * inner ℝ (grad3 φ x) (grad3 H.h x) +
      u x * chiCut'' τ (H.h x) * ‖grad3 H.h x‖ ^ 2 := fun x hx => by
    have hdφ := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) hcontDiff_φ hx
    have hdh := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) H.contDiff_h hx
    have hdg := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide)
      (contDiffOn_grad3 D.isOpen_Ω H.contDiff_h) hx
    have hdu : DifferentiableAt ℝ u x :=
      differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) hu_cd hx
    have hdc : DifferentiableAt ℝ (fun y => chiCut' τ (H.h y)) x :=
      (hasDerivAt_chiCut' hτ0 (H.h x)).differentiableAt.comp x hdh
    have hgu : grad3 u x = ((p + 1) * (φ x + δ) ^ p) • grad3 φ x := by
      have hd_pow : HasDerivAt (fun t : ℝ => (t + δ) ^ (p + 1) - δ ^ (p + 1))
          ((p + 1) * (φ x + δ) ^ p) (φ x) := by
        have h1 : HasDerivAt (fun t : ℝ => t + δ) 1 (φ x) := by
          simpa using (hasDerivAt_id (φ x)).add_const δ
        have h2 := h1.rpow_const (p := p + 1) (Or.inl (hpos_cl x (subset_closure hx)).ne')
        have h3 := h2.sub_const (δ ^ (p + 1))
        simpa [add_sub_cancel_right] using h3
      exact grad3_comp_real hd_pow hdφ
    have hgc : grad3 (fun y => chiCut' τ (H.h y)) x = chiCut'' τ (H.h x) • grad3 H.h x :=
      grad3_comp_real (hasDerivAt_chiCut' hτ0 (H.h x)) hdh
    have hg_prod : grad3 (fun y => u y * chiCut' τ (H.h y)) x =
        chiCut' τ (H.h x) • grad3 u x + u x • grad3 (fun y => chiCut' τ (H.h y)) x := by
      ext i
      simp only [grad3_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [partial3_mul i _ _ hdu hdc]; ring
    have hdiff_prod : DifferentiableAt ℝ (fun y => u y * chiCut' τ (H.h y)) x := hdu.mul hdc
    rw [div3_smul hdiff_prod hdg, div3_grad3, H.harmonic_h x hx, mul_zero, add_zero,
      hg_prod, hgu, hgc, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_left, conj_trivial, conj_trivial, conj_trivial, conj_trivial,
      real_inner_self_eq_norm_sq]
    ring
  have hInt1 : IntegrableOn (fun x => chiCut' τ (H.h x) * ((p + 1) * (φ x + δ) ^ p) *
      inner ℝ (grad3 φ x) (grad3 H.h x)) D.Ω volume := by
    have hc : ContinuousOn (fun x => chiCut' τ (H.h x) * ((p + 1) * (φ x + δ) ^ p) *
        inner ℝ (grad3 φ x) (grad3 H.h x)) (closure D.Ω) :=
      (((contDiff_chiCut' hτ0).continuous.comp_continuousOn H.contOn_h).mul
        (continuousOn_const.mul ((hcontOn_φ.add continuousOn_const).rpow_const
          (fun y hy => Or.inl (hpos_cl y hy).ne')))).mul
        (hcontOn_grad_φ.inner H.contOn_grad_h)
    exact (hc.integrableOn_compact D.isCompact_closure_Ω).mono_set subset_closure
  have hInt2 : IntegrableOn (fun x => u x * chiCut'' τ (H.h x) * ‖grad3 H.h x‖ ^ 2)
      D.Ω volume := by
    have hc : ContinuousOn (fun x => u x * chiCut'' τ (H.h x) * ‖grad3 H.h x‖ ^ 2)
        (closure D.Ω) :=
      (hu_cont.mul ((continuous_chiCut'' hτ0).comp_continuousOn H.contOn_h)).mul
        (H.contOn_grad_h.norm.pow 2)
    exact (hc.integrableOn_compact D.isCompact_closure_Ω).mono_set subset_closure
  have hInt_div : IntegrableOn (div3 K) D.Ω volume :=
    (hInt1.add hInt2).congr_fun (fun x hx => by
      dsimp only [Pi.add_apply]; rw [hdiv x hx]) D.isOpen_Ω.measurableSet
  have hΓ₀ : ∀ x ∈ D.Γ₀, inner ℝ (K x) (D.ν x) = 0 := fun x hx => by
    simp only [K, u, hφ_Γ₀ x hx, zero_add, sub_self, zero_mul, zero_smul, inner_zero_left]
  have hΓ₁ : ∀ x ∈ D.Γ₁, inner ℝ (K x) (D.ν x) = 0 := fun x hx => by
    simp only [K, H.h_Γ₁ x hx, chiCut'_of_ge hτ0 hτ1, mul_zero, zero_smul, inner_zero_left]
  have hΓN : ∀ x ∈ D.ΓN, inner ℝ (K x) (D.ν x) = 0 := fun x hx => by
    simp only [K, inner_smul_left, conj_trivial, H.h_ΓN x hx, mul_zero]
  have hgreen := D.gauss_green K hK_cd hK_cont hInt_div
    ((integrableOn_zero (μ := D.σ₀) (s := D.Γ₀)).congr_fun (fun x hx => (hΓ₀ x hx).symm)
      D.measurableSet_Γ₀)
    ((integrableOn_zero (μ := D.σ₁) (s := D.Γ₁)).congr_fun (fun x hx => (hΓ₁ x hx).symm)
      D.measurableSet_Γ₁)
    ((integrableOn_zero (μ := D.σN) (s := D.ΓN)).congr_fun (fun x hx => (hΓN x hx).symm)
      D.measurableSet_ΓN)
  rw [setIntegral_congr_fun D.isOpen_Ω.measurableSet hdiv,
    integral_add hInt1 hInt2,
    setIntegral_congr_fun D.measurableSet_Γ₀ hΓ₀,
    setIntegral_congr_fun D.measurableSet_Γ₁ hΓ₁,
    setIntegral_congr_fun D.measurableSet_ΓN hΓN] at hgreen
  simp only [integral_zero, add_zero] at hgreen
  have h2_nonpos : ∫ x in D.Ω, u x * chiCut'' τ (H.h x) * ‖grad3 H.h x‖ ^ 2 ≤ 0 := by
    refine setIntegral_nonpos D.isOpen_Ω.measurableSet fun x hx => ?_
    have hu_nn : 0 ≤ u x := by
      dsimp only [u]
      have h1 : δ ^ (p + 1) ≤ (φ x + δ) ^ (p + 1) :=
        Real.rpow_le_rpow hδ.le (by linarith [hφ_nonneg x (subset_closure hx)]) (by linarith)
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hu_nn (chiCut''_nonpos hτ0)) (sq_nonneg _)
  linarith

/-- Exact Sturm–Picone cancellation for `W_ε = wpEps p ε ∘ h` and `η_ε = h + ε` when `Δh = 0`. -/
lemma wpEps_sturm_picone_zero {Ω : Set Point3} (hΩ : IsOpen Ω) {h : Point3 → ℝ}
    (hh : ContDiffOn ℝ 2 h Ω) (hharm : ∀ x ∈ Ω, laplacian3 h x = 0)
    (hh_pos : ∀ x ∈ Ω, 0 < h x) {p ε : ℝ} (hp0 : 0 ≤ p) (hε : 0 < ε)
    {x : Point3} (hx : x ∈ Ω) :
    laplacian3 (fun y => wpEps p ε (h y)) x +
      (4 * p / (p + 1)) * (inner ℝ (grad3 (fun y => wpEps p ε (h y)) x)
        (grad3 (fun y => h y + ε) x) / (h x + ε)) +
      (4 * p / (p + 1)) * wpEps p ε (h x) *
        (laplacian3 (fun y => h y + ε) x / (h x + ε)) = 0 := by
  have h1e : 0 < 1 + ε := by linarith
  have hhe : ∀ y ∈ Ω, 0 < h y + ε := fun y hy => by linarith [hh_pos y hy]
  have hdh := differentiableAt_of_contDiffOn hΩ (by decide) hh hx
  have hgrad_W : grad3 (fun y => wpEps p ε (h y)) x =
      (-((h x + ε) ^ (-((4 * p) / (p + 1))))) • grad3 h x :=
    grad3_comp_real (hasDerivAt_wpEps hp0 (hhe x hx) h1e) hdh
  have hlap_W : laplacian3 (fun y => wpEps p ε (h y)) x =
      (4 * p / (p + 1)) * (h x + ε) ^ (-((4 * p) / (p + 1)) - 1) * ‖grad3 h x‖ ^ 2 := by
    have hsum_eq : laplacian3 (fun y => wpEps p ε (h y)) x =
        (4 * p / (p + 1)) * (h x + ε) ^ (-((4 * p) / (p + 1)) - 1) * ‖grad3 h x‖ ^ 2 +
          (-((h x + ε) ^ (-((4 * p) / (p + 1))))) * laplacian3 h x := by
      unfold laplacian3
      rw [norm_sq_grad3_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq : partial3 i (fun y => wpEps p ε (h y)) =ᶠ[𝓝 x]
          fun y => (-((h y + ε) ^ (-((4 * p) / (p + 1))))) * partial3 i h y := by
        filter_upwards [hΩ.mem_nhds hx] with y hy
        exact partial3_comp_real i (hasDerivAt_wpEps hp0 (hhe y hy) h1e)
          (differentiableAt_of_contDiffOn hΩ (by decide) hh hy)
      have hdiff_d : DifferentiableAt ℝ (fun y => -((h y + ε) ^ (-((4 * p) / (p + 1))))) x :=
        ((hasDerivAt_wpEps_deriv hp0 (hhe x hx)).comp_hasFDerivAt x hdh.hasFDerivAt).differentiableAt
      have hdiff_pi : DifferentiableAt ℝ (partial3 i h) x :=
        differentiableAt_of_contDiffOn hΩ (by decide) (contDiffOn_partial3 hΩ hh i) hx
      rw [partial3_congr_nhds i heq, partial3_mul i _ _ hdiff_d hdiff_pi,
        partial3_comp_real i (hasDerivAt_wpEps_deriv hp0 (hhe x hx)) hdh]
      ring
    rw [hsum_eq, hharm x hx, mul_zero, add_zero]
  rw [hlap_W, hgrad_W, grad3_add_const h ε hdh, laplacian3_add_const hΩ ε hh hx, hharm x hx,
    zero_div, mul_zero, add_zero, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
  have hpow_div : (h x + ε) ^ (-((4 * p) / (p + 1))) / (h x + ε) =
      (h x + ε) ^ (-((4 * p) / (p + 1)) - 1) := by
    rw [Real.rpow_sub (hhe x hx), Real.rpow_one]
  have hmul : -((h x + ε) ^ (-((4 * p) / (p + 1)))) * ‖grad3 h x‖ ^ 2 / (h x + ε) =
      -((h x + ε) ^ (-((4 * p) / (p + 1)) - 1)) * ‖grad3 h x‖ ^ 2 := by
    rw [← hpow_div]; ring
  rw [hmul]
  ring

/-- MVT bound near `t = 0`: `|wpEps p ε t - wpEps p ε 0| ≤ ε^(-4p/(p+1)) * t` for `t ≥ 0`. -/
lemma abs_wpEps_sub_zero_le {p ε t : ℝ} (hp0 : 0 ≤ p) (hε : 0 < ε) (ht : 0 ≤ t) :
    |wpEps p ε t - wpEps p ε 0| ≤ ε ^ (-((4 * p) / (p + 1))) * t := by
  have h1e : 0 < 1 + ε := by linarith
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hcont : ContinuousOn (wpEps p ε) (Set.Icc 0 t) :=
      (contDiffOn_wpEps hp0 hε).continuousOn.mono fun s hs => by
        simp only [Set.mem_Ioi]; linarith [hs.1]
    have hderiv : ∀ s ∈ Set.Ioo 0 t,
        HasDerivAt (wpEps p ε) (-((s + ε) ^ (-((4 * p) / (p + 1))))) s := fun s hs =>
      hasDerivAt_wpEps hp0 (by linarith [hs.1]) h1e
    rcases exists_hasDerivAt_eq_slope (wpEps p ε)
        (fun s => -((s + ε) ^ (-((4 * p) / (p + 1))))) ht_pos hcont hderiv with ⟨ξ, hξ, hslope⟩
    have hsub : wpEps p ε t - wpEps p ε 0 = -((ξ + ε) ^ (-((4 * p) / (p + 1)))) * t := by
      have ht_ne : t - 0 ≠ 0 := by linarith
      rw [sub_zero] at hslope
      have := (eq_div_iff ht_pos.ne').mp hslope
      linarith
    rw [hsub, abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos (by linarith [hξ.1]) _),
      abs_of_pos ht_pos]
    refine mul_le_mul_of_nonneg_right ?_ ht_pos.le
    rw [Real.rpow_neg (by linarith [hξ.1]), Real.rpow_neg hε.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hε _)
      (Real.rpow_le_rpow hε.le (by linarith [hξ.1]) (by positivity))

/-- MVT bound near `t = 1`: `wpEps p ε t ≤ (1/2 + ε)^(-4p/(p+1)) * (1 - t)` for `t ∈ [1/2, 1]`. -/
lemma wpEps_le_mul_one_sub {p ε t : ℝ} (hp0 : 0 ≤ p) (hε : 0 < ε)
    (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    wpEps p ε t ≤ (1 / 2 + ε) ^ (-((4 * p) / (p + 1))) * (1 - t) := by
  have h1e : 0 < 1 + ε := by linarith
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · simp [wpEps_one p ε hε]
  · have hcont : ContinuousOn (wpEps p ε) (Set.Icc t 1) :=
      (contDiffOn_wpEps hp0 hε).continuousOn.mono fun s hs => by
        simp only [Set.mem_Ioi]; linarith [hs.1]
    have hderiv : ∀ s ∈ Set.Ioo t 1,
        HasDerivAt (wpEps p ε) (-((s + ε) ^ (-((4 * p) / (p + 1))))) s := fun s hs =>
      hasDerivAt_wpEps hp0 (by linarith [hs.1]) h1e
    rcases exists_hasDerivAt_eq_slope (wpEps p ε)
        (fun s => -((s + ε) ^ (-((4 * p) / (p + 1))))) ht_lt hcont hderiv with ⟨ξ, hξ, hslope⟩
    rw [wpEps_one p ε hε, zero_sub] at hslope
    have hsub : wpEps p ε t = (ξ + ε) ^ (-((4 * p) / (p + 1))) * (1 - t) := by
      have h1mt : 1 - t ≠ 0 := by linarith
      have := (eq_div_iff h1mt).mp hslope
      linarith
    rw [hsub]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    rw [Real.rpow_neg (by linarith [hξ.1]), Real.rpow_neg (by linarith)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_le_rpow (by linarith) (by linarith [hξ.1]) (by positivity))

/-- Appendix A.1(i)–(ii) regularized `(ε, δ)` bulk bound via smooth concave cutoffs `chiCut`,
requiring zero pointwise normal-derivative sign assumptions on `Γ₀` or `Γ₁`. -/
lemma master_reg_bound_delta_cutoff (D : DiodeDomain) {ε₀ V p : ℝ} (hε₀ : 0 < ε₀) (hV : 0 < V)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (H : VacuumPotential D ε₀) {φ : Point3 → ℝ}
    (hcontOn_φ : ContinuousOn φ (closure D.Ω))
    (hcontDiff_φ : ContDiffOn ℝ 2 φ D.Ω)
    (hcontOn_grad_φ : ContinuousOn (grad3 φ) (closure D.Ω))
    (hφ_nonneg : ∀ x ∈ closure D.Ω, 0 ≤ φ x)
    (hlap_nonneg : ∀ x ∈ D.Ω, 0 ≤ laplacian3 φ x)
    (hφ_Γ₀ : ∀ x ∈ D.Γ₀, φ x = 0)
    (hφ_Γ₁_le : ∀ x ∈ D.Γ₁, φ x ≤ V)
    (hφ_ΓN : ∀ x ∈ D.ΓN, inner ℝ (grad3 φ x) (D.ν x) = 0)
    (hint_lap_φ : IntegrableOn (laplacian3 φ) D.Ω volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C_Γ₀ : ℝ, ∀ δ > 0,
      IntegrableOn (fun x =>
        wpEps p ε (H.h x) * ((p + 1) * (φ x) ^ p * laplacian3 φ x +
          (4 * p / (p + 1)) * (H.h x + ε) ^ 2 *
            ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / (H.h y + ε)) x‖ ^ 2)) D.Ω volume ∧
      ∫ x in D.Ω,
        wpEps p ε (H.h x) * ((p + 1) * (φ x) ^ p * laplacian3 φ x +
          (4 * p / (p + 1)) * (H.h x + ε) ^ 2 *
            ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / (H.h y + ε)) x‖ ^ 2) ≤
      (V + δ) ^ (p + 1) * ((1 + ε) ^ (-((4 * p) / (p + 1))) * (H.Cvac / ε₀)) +
        δ ^ (p + 1) * C_Γ₀ := by
  set c : ℝ := 4 * p / (p + 1)
  have hc0 : 0 ≤ c := by positivity
  have h1e : 0 < 1 + ε := by linarith
  -- `0 ≤ h ≤ 1` on `closure D.Ω`
  have hh_nonneg_cl : ∀ x ∈ closure D.Ω, 0 ≤ H.h x := by
    intro x hx
    have hlim : Tendsto H.h (𝓝[D.Ω] x) (𝓝 (H.h x)) :=
      (H.contOn_h x hx).mono_left (nhdsWithin_mono x subset_closure)
    have : NeBot (𝓝[D.Ω] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun y hy => (H.h_pos y hy).le)
  have hh_le_one_cl : ∀ x ∈ closure D.Ω, H.h x ≤ 1 := by
    intro x hx
    have hlim : Tendsto H.h (𝓝[D.Ω] x) (𝓝 (H.h x)) :=
      (H.contOn_h x hx).mono_left (nhdsWithin_mono x subset_closure)
    have : NeBot (𝓝[D.Ω] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
    exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun y hy => (H.h_lt_one y hy).le)
  -- `φ ≤ V * H.h` on `closure D.Ω` via `D.weak_max_principle`
  have hφ_le_Vh : ∀ x ∈ closure D.Ω, φ x ≤ V * H.h x := by
    let u : Point3 → ℝ := fun y => φ y - V * H.h y
    have hu_le : ∀ x ∈ closure D.Ω, u x ≤ 0 := D.weak_max_principle u
      (hcontOn_φ.sub (continuousOn_const.mul H.contOn_h))
      (hcontDiff_φ.sub (contDiffOn_const.mul H.contDiff_h))
      (fun x hx _ => by
        have h1 := laplacian3_sub D.isOpen_Ω hcontDiff_φ ((contDiffOn_const (c := V)).mul H.contDiff_h) hx
        have h2 := laplacian3_const_mul D.isOpen_Ω V H.contDiff_h hx
        dsimp only [u]; rw [h1, h2, H.harmonic_h x hx, mul_zero, sub_zero]
        exact hlap_nonneg x hx)
      (fun x hx => by dsimp only [u]; rw [hφ_Γ₀ x hx, H.h_Γ₀ x hx]; linarith)
      (fun x hx => by dsimp only [u]; rw [H.h_Γ₁ x hx]; linarith [hφ_Γ₁_le x hx])
      (fun x hx => by
        have h1 := tendsto_inner_grad3_of_continuousOn hcontOn_grad_φ hx (hφ_ΓN x hx)
        have h2 := tendsto_inner_grad3_of_continuousOn H.contOn_grad_h hx (H.h_ΓN x hx)
        have hlim : Tendsto (fun y => inner ℝ (grad3 φ y) (D.ν x) -
            V * inner ℝ (grad3 H.h y) (D.ν x)) (𝓝[D.Ω] x) (𝓝 (0 - V * 0)) :=
          h1.sub (tendsto_const_nhds.mul h2)
        rw [mul_zero, sub_zero] at hlim
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hdφ := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) hcontDiff_φ hy
        have hdh := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) H.contDiff_h hy
        dsimp only [u]
        rw [grad3_sub _ _ hdφ (hdh.const_mul V), grad3_const_mul V H.h hdh,
          inner_sub_left, inner_smul_left, conj_trivial])
    intro x hx; linarith [hu_le x hx]
  -- Regularized weight `W = wpEps p ε ∘ H.h` and `η = H.h + ε`
  let W : Point3 → ℝ := fun y => wpEps p ε (H.h y)
  let η : Point3 → ℝ := fun y => H.h y + ε
  let gW : Point3 → Point3 := fun y => (-((H.h y + ε) ^ (-c))) • grad3 H.h y
  have hW_cd : ContDiffOn ℝ 2 W D.Ω :=
    (contDiffOn_wpEps hp0 hε).comp H.contDiff_h (fun y hy => by
      simp only [Set.mem_Ioi]; linarith [H.h_pos y hy])
  have hW_cont : ContinuousOn W (closure D.Ω) :=
    (contDiffOn_wpEps hp0 hε).continuousOn.comp H.contOn_h (fun y hy => by
      simp only [Set.mem_Ioi]; linarith [hh_nonneg_cl y hy])
  have hW_nonneg : ∀ x ∈ closure D.Ω, 0 ≤ W x := fun x hx =>
    wpEps_nonneg hp0 hp1 hε (hh_nonneg_cl x hx) (hh_le_one_cl x hx)
  have hW_le_zero : ∀ x ∈ closure D.Ω, W x ≤ wpEps p ε 0 := by
    intro x hx
    rcases eq_or_lt_of_le (hh_nonneg_cl x hx) with h0 | hpos
    · simp only [W, ← h0, le_rfl]
    · have hcont_w : ContinuousOn (wpEps p ε) (Set.Icc 0 (H.h x)) :=
        (contDiffOn_wpEps hp0 hε).continuousOn.mono fun s hs => by
          simp only [Set.mem_Ioi]; linarith [hs.1]
      have hd_w : ∀ s ∈ Set.Ioo 0 (H.h x),
          HasDerivAt (wpEps p ε) (-((s + ε) ^ (-c))) s := fun s hs =>
        hasDerivAt_wpEps hp0 (by linarith [hs.1]) h1e
      rcases exists_hasDerivAt_eq_slope (wpEps p ε) (fun s => -((s + ε) ^ (-c))) hpos hcont_w hd_w
        with ⟨ξ, hξ, hslope⟩
      have hneg : -((ξ + ε) ^ (-c)) ≤ 0 := by
        have := Real.rpow_pos_of_pos (show 0 < ξ + ε by linarith [hξ.1]) (-c)
        linarith
      rw [hslope] at hneg
      have hmul := mul_nonpos_of_nonpos_of_nonneg hneg (show 0 ≤ H.h x - 0 by linarith)
      rw [div_mul_cancel₀ _ (by linarith)] at hmul
      dsimp only [W]; linarith
  have hgW_eq : ∀ x ∈ D.Ω, gW x = grad3 W x := fun x hx => by
    have hdh := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) H.contDiff_h hx
    exact (grad3_comp_real (hasDerivAt_wpEps hp0 (by linarith [H.h_pos x hx]) h1e) hdh).symm
  have hgW_cont : ContinuousOn gW (closure D.Ω) :=
    (((H.contOn_h.add continuousOn_const).rpow_const
      (fun y hy => Or.inl (by change H.h y + ε ≠ 0; linarith [hh_nonneg_cl y hy]))).neg).smul
      H.contOn_grad_h
  have hη_cd : ContDiffOn ℝ 2 η D.Ω := H.contDiff_h.add contDiffOn_const
  have hη_cont : ContinuousOn η (closure D.Ω) := H.contOn_h.add continuousOn_const
  have hη_pos_cl : ∀ x ∈ closure D.Ω, 0 < η x := fun x hx => by
    dsimp only [η]; linarith [hh_nonneg_cl x hx]
  have hgη_eq : ∀ x ∈ D.Ω, grad3 H.h x = grad3 η x := fun x hx =>
    (grad3_add_const H.h ε (differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) H.contDiff_h hx)).symm
  refine ⟨c * (wpEps p ε 0 / ε) * (H.Cvac / ε₀), ?_⟩
  intro δ hδ
  have hpos_cl : ∀ x ∈ closure D.Ω, 0 < φ x + δ := fun x hx => by linarith [hφ_nonneg x hx]
  let F : Point3 → Point3 := fun y =>
    (W y * ((p + 1) * (φ y + δ) ^ p)) • grad3 φ y -
    ((φ y + δ) ^ (p + 1)) • gW y -
    (c * W y * (φ y + δ) ^ (p + 1) / η y) • grad3 H.h y
  let F_int : Point3 → Point3 := fun y =>
    (W y * ((p + 1) * (φ y + δ) ^ p)) • grad3 φ y -
    ((φ y + δ) ^ (p + 1)) • grad3 W y -
    (c * W y * (φ y + δ) ^ (p + 1) / η y) • grad3 η y
  have hF_eq_int : ∀ y ∈ D.Ω, F y = F_int y := fun y hy => by
    simp only [F, F_int, hgW_eq y hy, hgη_eq y hy]
  have hF_cd : ContDiffOn ℝ 1 F D.Ω := by
    have h1 : ContDiffOn ℝ 1 (fun y => (φ y + δ) ^ p) D.Ω :=
      ((hcontDiff_φ.of_le (by norm_num)).add contDiffOn_const).rpow_const_of_ne
        (fun y hy => (hpos_cl y (subset_closure hy)).ne')
    have h2 : ContDiffOn ℝ 1 (fun y => (φ y + δ) ^ (p + 1)) D.Ω :=
      ((hcontDiff_φ.of_le (by norm_num)).add contDiffOn_const).rpow_const_of_ne
        (fun y hy => (hpos_cl y (subset_closure hy)).ne')
    have hW1 : ContDiffOn ℝ 1 W D.Ω := hW_cd.of_le (by norm_num)
    have hη1 : ContDiffOn ℝ 1 η D.Ω := hη_cd.of_le (by norm_num)
    have hF_int_cd : ContDiffOn ℝ 1 F_int D.Ω :=
      ((hW1.mul (contDiffOn_const.mul h1)).smul (contDiffOn_grad3 D.isOpen_Ω hcontDiff_φ)).sub
        (h2.smul (contDiffOn_grad3 D.isOpen_Ω hW_cd)) |>.sub
        ((((contDiffOn_const.mul hW1).mul h2).div hη1
          (fun y hy => (hη_pos_cl y (subset_closure hy)).ne')).smul
          (contDiffOn_grad3 D.isOpen_Ω hη_cd))
    exact hF_int_cd.congr hF_eq_int
  have hcont_p : ContinuousOn (fun y => (φ y + δ) ^ p) (closure D.Ω) :=
    (hcontOn_φ.add continuousOn_const).rpow_const (fun y hy => Or.inl (hpos_cl y hy).ne')
  have hcont_p1 : ContinuousOn (fun y => (φ y + δ) ^ (p + 1)) (closure D.Ω) :=
    (hcontOn_φ.add continuousOn_const).rpow_const (fun y hy => Or.inl (hpos_cl y hy).ne')
  have hcont_pm1 : ContinuousOn (fun y => (φ y + δ) ^ (p - 1)) (closure D.Ω) :=
    (hcontOn_φ.add continuousOn_const).rpow_const (fun y hy => Or.inl (hpos_cl y hy).ne')
  have hF_cont : ContinuousOn F (closure D.Ω) :=
    ((hW_cont.mul (continuousOn_const.mul hcont_p)).smul hcontOn_grad_φ).sub
      (hcont_p1.smul hgW_cont) |>.sub
      ((((continuousOn_const.mul hW_cont).mul hcont_p1).div hη_cont
        (fun y hy => (hη_pos_cl y hy).ne')).smul H.contOn_grad_h)
  have mul_bdd_int : ∀ {a b : Point3 → ℝ}, ContinuousOn a (closure D.Ω) →
      IntegrableOn b D.Ω volume → IntegrableOn (fun x => a x * b x) D.Ω volume := by
    intro a b ha hb
    rcases D.isCompact_closure_Ω.exists_bound_of_continuousOn ha with ⟨M, hM⟩
    refine hb.bdd_mul (c := M) ((ha.mono subset_closure).aestronglyMeasurable D.isOpen_Ω.measurableSet) ?_
    filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet] with x hx
    exact hM x (subset_closure hx)
  -- Pointwise divergence of `F` on `D.Ω` (with exact Sturm–Picone cancellation `= 0`!)
  have hdiv_F : ∀ x ∈ D.Ω, div3 F x =
      W x * ((p + 1) * (φ x + δ) ^ p * laplacian3 φ x +
        c * (η x) ^ 2 * ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2) := by
    intro x hx
    have hcongr : div3 F x = div3 F_int x := by
      unfold div3
      refine Finset.sum_congr rfl fun i _ => partial3_congr_nhds i ?_
      filter_upwards [D.isOpen_Ω.mem_nhds hx] with y hy
      exact congrArg (fun v : Point3 => v i) (hF_eq_int y hy)
    rw [hcongr, div3_master_field D.isOpen_Ω hcontDiff_φ hW_cd hη_cd hp0 hδ
      (fun y hy => hφ_nonneg y (subset_closure hy))
      (fun y hy => hη_pos_cl y (subset_closure hy)) hx]
    have hsp0 := wpEps_sturm_picone_zero D.isOpen_Ω H.contDiff_h H.harmonic_h H.h_pos hp0 hε hx
    dsimp only [W, η, c] at hsp0 ⊢
    rw [hsp0, mul_zero, sub_zero]
  -- Integrability of the gradient-deficit and bulk terms
  have hInt_grad_div_sq :
      IntegrableOn (fun x => W x * (c * (η x) ^ 2 *
        ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2)) D.Ω volume := by
    have hpt : ∀ x ∈ D.Ω,
        ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2 ≤
          2 * (((p + 1) / 2) ^ 2 * (φ x + δ) ^ (p - 1) / (η x) ^ 2) * ‖grad3 φ x‖ ^ 2 +
          2 * ((φ x + δ) ^ (p + 1) / (η x) ^ 4) * ‖grad3 H.h x‖ ^ 2 := by
      intro x hx
      have hdφ := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) hcontDiff_φ hx
      have hdη := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) hη_cd hx
      have hηx := hη_pos_cl x (subset_closure hx)
      have hpos := hpos_cl x (subset_closure hx)
      have hd_φδ : DifferentiableAt ℝ (fun y => φ y + δ) x := hdφ.add (differentiableAt_const δ)
      have hdu : DifferentiableAt ℝ (fun y => (φ y + δ) ^ ((p + 1) / 2)) x :=
        differentiableAt_rpow_of_pos hd_φδ hpos.ne'
      have hge : grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x =
          (((p + 1) / 2 * (φ x + δ) ^ ((p - 1) / 2)) / η x) • grad3 φ x -
          ((φ x + δ) ^ ((p + 1) / 2) / (η x) ^ 2) • grad3 H.h x := by
        ext i
        simp only [grad3_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [partial3_div i _ η hdu hdη hηx.ne', ← grad3_apply η x i, ← hgη_eq x hx, grad3_apply]
        have hpu : partial3 i (fun y => (φ y + δ) ^ ((p + 1) / 2)) x =
            ((p + 1) / 2) * (φ x + δ) ^ ((p - 1) / 2) * partial3 i φ x := by
          have hd1 : HasDerivAt (fun t : ℝ => t ^ ((p + 1) / 2))
              (((p + 1) / 2) * (φ x + δ) ^ ((p - 1) / 2)) (φ x + δ) := by
            have := Real.hasDerivAt_rpow_const (p := (p + 1) / 2) (Or.inl hpos.ne')
            have hexp : (p + 1) / 2 - 1 = (p - 1) / 2 := by ring
            rwa [hexp] at this
          rw [partial3_comp_real i hd1 hd_φδ, partial3_add_const i φ δ hdφ]
        rw [hpu]; field_simp [hηx.ne']
      rw [hge]
      set a := (((p + 1) / 2 * (φ x + δ) ^ ((p - 1) / 2)) / η x) • grad3 φ x
      set b := ((φ x + δ) ^ ((p + 1) / 2) / (η x) ^ 2) • grad3 H.h x
      have htri : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
        have h1 : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
        have h2 : (‖a‖ + ‖b‖) ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
        exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2
      have ha_sq : ‖a‖ ^ 2 = (((p + 1) / 2) ^ 2 * (φ x + δ) ^ (p - 1) / (η x) ^ 2) * ‖grad3 φ x‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, mul_pow]
        have hpow2 : ((φ x + δ) ^ ((p - 1) / 2)) ^ 2 = (φ x + δ) ^ (p - 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; congr 1; norm_num
        rw [hpow2]
      have hb_sq : ‖b‖ ^ 2 = ((φ x + δ) ^ (p + 1) / (η x) ^ 4) * ‖grad3 H.h x‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, ← pow_mul]
        have hpow2 : ((φ x + δ) ^ ((p + 1) / 2)) ^ 2 = (φ x + δ) ^ (p + 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; congr 1; norm_num
        rw [hpow2]
      rw [ha_sq, hb_sq] at htri; linarith
    have hcont_bound : ContinuousOn (fun x =>
        W x * (c * (η x) ^ 2 *
          (2 * (((p + 1) / 2) ^ 2 * (φ x + δ) ^ (p - 1) / (η x) ^ 2) * ‖grad3 φ x‖ ^ 2 +
           2 * ((φ x + δ) ^ (p + 1) / (η x) ^ 4) * ‖grad3 H.h x‖ ^ 2))) (closure D.Ω) := by
      have h1 : ContinuousOn (fun x => 2 * (((p + 1) / 2) ^ 2 * (φ x + δ) ^ (p - 1) / (η x) ^ 2) *
          ‖grad3 φ x‖ ^ 2) (closure D.Ω) :=
        (continuousOn_const.mul ((continuousOn_const.mul hcont_pm1).div (hη_cont.pow 2)
          (fun y hy => pow_ne_zero 2 (hη_pos_cl y hy).ne'))).mul (hcontOn_grad_φ.norm.pow 2)
      have h2 : ContinuousOn (fun x => 2 * ((φ x + δ) ^ (p + 1) / (η x) ^ 4) *
          ‖grad3 H.h x‖ ^ 2) (closure D.Ω) :=
        (continuousOn_const.mul (hcont_p1.div (hη_cont.pow 4)
          (fun y hy => pow_ne_zero 4 (hη_pos_cl y hy).ne'))).mul (H.contOn_grad_h.norm.pow 2)
      exact hW_cont.mul ((continuousOn_const.mul (hη_cont.pow 2)).mul (h1.add h2))
    have hInt_bound : IntegrableOn (fun x =>
        W x * (c * (η x) ^ 2 *
          (2 * (((p + 1) / 2) ^ 2 * (φ x + δ) ^ (p - 1) / (η x) ^ 2) * ‖grad3 φ x‖ ^ 2 +
           2 * ((φ x + δ) ^ (p + 1) / (η x) ^ 4) * ‖grad3 H.h x‖ ^ 2))) D.Ω volume :=
      (hcont_bound.integrableOn_compact D.isCompact_closure_Ω).mono_set subset_closure
    have hmeas : AEStronglyMeasurable (fun x => W x * (c * (η x) ^ 2 *
        ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2)) (volume.restrict D.Ω) := by
      have hcd_q : ContDiffOn ℝ 1 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) D.Ω :=
        ((hcontDiff_φ.of_le (by norm_num)).add contDiffOn_const).rpow_const_of_ne
          (fun y hy => (hpos_cl y (subset_closure hy)).ne') |>.div
          (hη_cd.of_le (by norm_num)) (fun y hy => (hη_pos_cl y (subset_closure hy)).ne')
      have hcont_g : ContinuousOn (grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y)) D.Ω := by
        have h1 : ContinuousOn (fderiv ℝ (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y)) D.Ω := by
          have h2 := (hcd_q.continuousOn_fderivWithin D.isOpen_Ω.uniqueDiffOn (by decide))
          exact h2.congr fun y hy => (fderivWithin_of_isOpen D.isOpen_Ω hy).symm
        have hpi : ContinuousOn (fun x (i : Fin 3) =>
            partial3 i (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x) D.Ω :=
          continuousOn_pi.mpr fun i =>
            (ContinuousLinearMap.apply ℝ ℝ (e3 i)).continuous.comp_continuousOn h1
        exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn hpi
      have hc_all : ContinuousOn (fun x => W x * (c * (η x) ^ 2 *
          ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2)) D.Ω :=
        (hW_cont.mono subset_closure).mul
          ((continuousOn_const.mul ((hη_cont.mono subset_closure).pow 2)).mul (hcont_g.norm.pow 2))
      exact hc_all.aestronglyMeasurable D.isOpen_Ω.measurableSet
    refine hInt_bound.mono' hmeas ?_
    filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet] with x hx
    have hnonneg : 0 ≤ W x * (c * (η x) ^ 2 *
        ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2) := by
      have := hW_nonneg x (subset_closure hx); positivity
    rw [Real.norm_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hpt x hx) (by positivity))
      (hW_nonneg x (subset_closure hx))
  have hInt_term1 : IntegrableOn (fun x => W x * ((p + 1) * (φ x + δ) ^ p * laplacian3 φ x)) D.Ω volume :=
    (mul_bdd_int (hW_cont.mul ((continuousOn_const (c := p + 1)).mul hcont_p)) hint_lap_φ).congr_fun
      (fun x _ => by dsimp only [Pi.mul_apply]; ring) D.isOpen_Ω.measurableSet
  have hInt_divF : IntegrableOn (div3 F) D.Ω volume :=
    (hInt_term1.add hInt_grad_div_sq).congr_fun (fun x hx => by
      dsimp only [Pi.add_apply]; rw [hdiv_F x hx]; ring) D.isOpen_Ω.measurableSet
  let lhs : Point3 → ℝ := fun x =>
    W x * ((p + 1) * (φ x) ^ p * laplacian3 φ x +
      c * (η x) ^ 2 * ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / η y) x‖ ^ 2)
  have hlhs_int : IntegrableOn lhs D.Ω volume := by
    have h1 : IntegrableOn (fun x => W x * ((p + 1) * (φ x) ^ p * laplacian3 φ x)) D.Ω volume :=
      (mul_bdd_int (hW_cont.mul ((continuousOn_const (c := p + 1)).mul
        (hcontOn_φ.rpow_const (fun y hy => Or.inr hp0)))) hint_lap_φ).congr_fun
        (fun x _ => by dsimp only [Pi.mul_apply]; ring) D.isOpen_Ω.measurableSet
    exact (h1.add hInt_grad_div_sq).congr_fun (fun x _ => by
      dsimp only [Pi.add_apply, lhs]; ring) D.isOpen_Ω.measurableSet
  have hlhs_nonneg : ∀ x ∈ D.Ω, 0 ≤ lhs x := fun x hx => by
    have := hW_nonneg x (subset_closure hx); have := hφ_nonneg x (subset_closure hx)
    have := hlap_nonneg x hx; dsimp only [lhs]; positivity
  have hlhs_le_divF : ∀ x ∈ D.Ω, lhs x ≤ div3 F x := fun x hx => by
    rw [hdiv_F x hx]; dsimp only [lhs]
    have hpow : (φ x) ^ p ≤ (φ x + δ) ^ p :=
      Real.rpow_le_rpow (hφ_nonneg x (subset_closure hx)) (by linarith) hp0
    have hW0 := hW_nonneg x (subset_closure hx)
    have hlap0 := hlap_nonneg x hx
    have h1 : (p + 1) * (φ x) ^ p * laplacian3 φ x ≤ (p + 1) * (φ x + δ) ^ p * laplacian3 φ x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith)) hlap0
    nlinarith
  -- Cutoff bound for every `τ ∈ (0, 1/5]`
  let domRem : Point3 → ℝ := fun y =>
    ((p + 1) * (φ y + δ) ^ p) * |inner ℝ (grad3 φ y) (grad3 H.h y)|
  have hdomRem_int : IntegrableOn domRem D.Ω volume := by
    have hc : ContinuousOn domRem (closure D.Ω) :=
      (continuousOn_const.mul hcont_p).mul ((hcontOn_grad_φ.inner H.contOn_grad_h).abs)
    exact (hc.integrableOn_compact D.isCompact_closure_Ω).mono_set subset_closure
  have hcut_bound : ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 5 →
      ∫ x in D.Ω, (chiCut τ (H.h x) * chiCut τ (1 - H.h x)) * lhs x ≤
        (3 * ε ^ (-c)) * (∫ x in D.Ω, Set.indicator {y | H.h y < τ} domRem x) +
        (3 * (1 / 2 + ε) ^ (-c)) * (∫ x in D.Ω, Set.indicator {y | 1 - τ < H.h y} domRem x) +
        (1 - τ + ε) ^ (-c) * (V + δ) ^ (p + 1) * (H.Cvac / ε₀) +
        c * (wpEps p ε 0 / ε) * (V * τ + δ) ^ (p + 1) * (H.Cvac / ε₀) := by
    intro τ hτ0 hτ_le
    have hτ1 : τ ≤ 1 := by linarith
    let β : Point3 → ℝ := fun y => chiCut τ (H.h y) * chiCut τ (1 - H.h y)
    have hβ_mem : ∀ x ∈ closure D.Ω, 0 ≤ β x ∧ β x ≤ 1 := fun x hx => by
      have h1 := chiCut_mem_Icc hτ0 (hh_nonneg_cl x hx)
      have h2 := chiCut_mem_Icc hτ0 (show 0 ≤ 1 - H.h x by linarith [hh_le_one_cl x hx])
      exact ⟨mul_nonneg h1.1 h2.1, by nlinarith⟩
    have hβ_cd : ContDiffOn ℝ 1 β D.Ω :=
      (((contDiff_chiCut hτ0).contDiffOn.of_le (by norm_num)).comp
        (H.contDiff_h.of_le (by norm_num)) (Set.mapsTo_univ _ _)).mul
        (((contDiff_chiCut hτ0).contDiffOn.of_le (by norm_num)).comp
          (contDiffOn_const.sub (H.contDiff_h.of_le (by norm_num))) (Set.mapsTo_univ _ _))
    have hβ_cont : ContinuousOn β (closure D.Ω) :=
      ((contDiff_chiCut hτ0).continuous.comp_continuousOn H.contOn_h).mul
        ((contDiff_chiCut hτ0).continuous.comp_continuousOn (continuousOn_const.sub H.contOn_h))
    have hgrad_β : ∀ x ∈ D.Ω, grad3 β x =
        (chiCut' τ (H.h x) - chiCut' τ (1 - H.h x)) • grad3 H.h x := by
      intro x hx
      have hdh := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) H.contDiff_h hx
      have hd1 : HasDerivAt (fun t : ℝ => chiCut τ t) (chiCut' τ (H.h x)) (H.h x) :=
        hasDerivAt_chiCut hτ0 (H.h x)
      have hd2 : HasDerivAt (fun t : ℝ => chiCut τ (1 - t)) (-chiCut' τ (1 - H.h x)) (H.h x) := by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) (H.h x) := by
          have h0 : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) (H.h x) :=
            (hasDerivAt_const (H.h x) (1 : ℝ)).sub (hasDerivAt_id (H.h x))
          simpa using h0
        have hc : HasDerivAt (fun t : ℝ => chiCut τ (1 - t))
            (chiCut' τ (1 - H.h x) * (-1)) (H.h x) :=
          (hasDerivAt_chiCut hτ0 (1 - H.h x)).comp (H.h x) hsub
        simpa using hc
      have hprod : HasDerivAt (fun t : ℝ => chiCut τ t * chiCut τ (1 - t))
          (chiCut' τ (H.h x) * chiCut τ (1 - H.h x) +
            chiCut τ (H.h x) * (-chiCut' τ (1 - H.h x))) (H.h x) := hd1.mul hd2
      have hsimp : chiCut' τ (H.h x) * chiCut τ (1 - H.h x) +
          chiCut τ (H.h x) * (-chiCut' τ (1 - H.h x)) =
          chiCut' τ (H.h x) - chiCut' τ (1 - H.h x) := by
        by_cases h1 : H.h x ≤ τ
        · have hge : τ ≤ 1 - H.h x := by linarith
          rw [chiCut_of_ge hτ0 hge, chiCut'_of_ge hτ0 hge]; ring
        · push Not at h1
          rw [chiCut_of_ge hτ0 h1.le, chiCut'_of_ge hτ0 h1.le]; ring
      rw [hsimp] at hprod
      exact grad3_comp_real hprod hdh
    -- Apply `D.gauss_green` to `β • F` (which vanishes on `Γ₀ ∪ Γ₁` and `·ν = 0` on `Γ_N`)
    let βF : Point3 → Point3 := fun y => β y • F y
    have hβF_div : ∀ x ∈ D.Ω, div3 βF x =
        β x * div3 F x + (chiCut' τ (H.h x) - chiCut' τ (1 - H.h x)) *
          inner ℝ (grad3 H.h x) (F x) := fun x hx => by
      have hdβ := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) hβ_cd hx
      have hdF := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) hF_cd hx
      rw [div3_smul hdβ hdF, hgrad_β x hx, inner_smul_left, conj_trivial]; ring
    have hInt_βdivF : IntegrableOn (fun x => β x * div3 F x) D.Ω volume :=
      mul_bdd_int hβ_cont hInt_divF
    have hInt_layer : IntegrableOn (fun x =>
        (chiCut' τ (H.h x) - chiCut' τ (1 - H.h x)) * inner ℝ (grad3 H.h x) (F x)) D.Ω volume := by
      have hc : ContinuousOn (fun x =>
          (chiCut' τ (H.h x) - chiCut' τ (1 - H.h x)) * inner ℝ (grad3 H.h x) (F x)) (closure D.Ω) :=
        (((contDiff_chiCut' hτ0).continuous.comp_continuousOn H.contOn_h).sub
          ((contDiff_chiCut' hτ0).continuous.comp_continuousOn
            (continuousOn_const.sub H.contOn_h))).mul (H.contOn_grad_h.inner hF_cont)
      exact (hc.integrableOn_compact D.isCompact_closure_Ω).mono_set subset_closure
    have hInt_βF_div : IntegrableOn (div3 βF) D.Ω volume :=
      (hInt_βdivF.add hInt_layer).congr_fun (fun x hx => by
        dsimp only [Pi.add_apply]; rw [hβF_div x hx]) D.isOpen_Ω.measurableSet
    have hΓ₀ : ∀ x ∈ D.Γ₀, inner ℝ (βF x) (D.ν x) = 0 := fun x hx => by
      simp only [βF, β, H.h_Γ₀ x hx, chiCut_zero hτ0, zero_mul, zero_smul, inner_zero_left]
    have hΓ₁ : ∀ x ∈ D.Γ₁, inner ℝ (βF x) (D.ν x) = 0 := fun x hx => by
      simp only [βF, β, H.h_Γ₁ x hx, sub_self, chiCut_zero hτ0, mul_zero, zero_smul, inner_zero_left]
    have hΓN : ∀ x ∈ D.ΓN, inner ℝ (βF x) (D.ν x) = 0 := fun x hx => by
      have hFN : inner ℝ (F x) (D.ν x) = 0 := by
        simp only [F, gW, inner_sub_left, inner_smul_left, conj_trivial,
          hφ_ΓN x hx, H.h_ΓN x hx, mul_zero, sub_zero]
      simp only [βF, inner_smul_left, conj_trivial, hFN, mul_zero]
    have hgreen := D.gauss_green βF (hβ_cd.smul hF_cd) (hβ_cont.smul hF_cont) hInt_βF_div
      ((integrableOn_zero (μ := D.σ₀) (s := D.Γ₀)).congr_fun (fun x hx => (hΓ₀ x hx).symm)
        D.measurableSet_Γ₀)
      ((integrableOn_zero (μ := D.σ₁) (s := D.Γ₁)).congr_fun (fun x hx => (hΓ₁ x hx).symm)
        D.measurableSet_Γ₁)
      ((integrableOn_zero (μ := D.σN) (s := D.ΓN)).congr_fun (fun x hx => (hΓN x hx).symm)
        D.measurableSet_ΓN)
    rw [setIntegral_congr_fun D.isOpen_Ω.measurableSet hβF_div,
      integral_add hInt_βdivF hInt_layer,
      setIntegral_congr_fun D.measurableSet_Γ₀ hΓ₀,
      setIntegral_congr_fun D.measurableSet_Γ₁ hΓ₁,
      setIntegral_congr_fun D.measurableSet_ΓN hΓN] at hgreen
    simp only [integral_zero, add_zero] at hgreen
    -- Now compare `∫ β lhs ≤ ∫ β div3 F = -∫ layer`
    have hβlhs_le : ∫ x in D.Ω, β x * lhs x ≤ ∫ x in D.Ω, β x * div3 F x :=
      setIntegral_mono_on (mul_bdd_int hβ_cont hlhs_int) hInt_βdivF D.isOpen_Ω.measurableSet
        fun x hx => mul_le_mul_of_nonneg_left (hlhs_le_divF x hx) (hβ_mem x (subset_closure hx)).1
    -- Pointwise upper bound on `-(chiCut' τ (h) - chiCut' τ (1 - h)) * ⟨∇h, F⟩`
    have hpt_neg_layer : ∀ x ∈ D.Ω,
        -((chiCut' τ (H.h x) - chiCut' τ (1 - H.h x)) * inner ℝ (grad3 H.h x) (F x)) ≤
        (-wpEps p ε 0) * (chiCut' τ (H.h x) * ((p + 1) * (φ x + δ) ^ p) *
            inner ℝ (grad3 φ x) (grad3 H.h x)) +
        (3 * ε ^ (-c)) * Set.indicator {y | H.h y < τ} domRem x +
        (3 * (1 / 2 + ε) ^ (-c)) * Set.indicator {y | 1 - τ < H.h y} domRem x +
        ((1 - τ + ε) ^ (-c) * (V + δ) ^ (p + 1)) * (chiCut' τ (1 - H.h x) * ‖grad3 H.h x‖ ^ 2) +
        (c * (wpEps p ε 0 / ε) * (V * τ + δ) ^ (p + 1)) * (chiCut' τ (H.h x) * ‖grad3 H.h x‖ ^ 2) := by
      intro x hx
      have hinner_F : inner ℝ (grad3 H.h x) (F x) =
          W x * ((p + 1) * (φ x + δ) ^ p) * inner ℝ (grad3 φ x) (grad3 H.h x) +
          (φ x + δ) ^ (p + 1) * (H.h x + ε) ^ (-c) * ‖grad3 H.h x‖ ^ 2 -
          (c * W x * (φ x + δ) ^ (p + 1) / (H.h x + ε)) * ‖grad3 H.h x‖ ^ 2 := by
        simp only [F, gW, η, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
          real_inner_comm (grad3 H.h x) (grad3 φ x)]
        ring
      rw [hinner_F]
      have hc1_nn := chiCut'_nonneg hτ0 (H.h x)
      have hc2_nn := chiCut'_nonneg hτ0 (1 - H.h x)
      have hW0_x := hW_nonneg x (subset_closure hx)
      have hW_le0 := hW_le_zero x (subset_closure hx)
      have hφ_pos := hpos_cl x (subset_closure hx)
      have hhe_pos : 0 < H.h x + ε := by linarith [H.h_pos x hx]
      -- Cathode remainder bound: `-(W x - W 0) * χ_τ'(h) * ... ≤ 3 ε^(-c) * 1_{h < τ} * domRem x`
      have hrem_c : -chiCut' τ (H.h x) * ((W x - wpEps p ε 0) * ((p + 1) * (φ x + δ) ^ p) *
            inner ℝ (grad3 φ x) (grad3 H.h x)) ≤
          (3 * ε ^ (-c)) * Set.indicator {y | H.h y < τ} domRem x := by
        by_cases hlt : H.h x < τ
        · rw [Set.indicator_of_mem hlt]
          have h1 : |W x - wpEps p ε 0| ≤ ε ^ (-c) * H.h x :=
            abs_wpEps_sub_zero_le hp0 hε (H.h_pos x hx).le
          have h2 : chiCut' τ (H.h x) * |W x - wpEps p ε 0| ≤ 3 * ε ^ (-c) := by
            calc chiCut' τ (H.h x) * |W x - wpEps p ε 0|
                ≤ (3 / τ) * (ε ^ (-c) * H.h x) :=
                  mul_le_mul (chiCut'_le hτ0 (H.h_pos x hx).le) h1 (abs_nonneg _) (by positivity)
              _ ≤ (3 / τ) * (ε ^ (-c) * τ) := by
                  gcongr
              _ = 3 * ε ^ (-c) := by field_simp [hτ0.ne']
          have h3 : -chiCut' τ (H.h x) * ((W x - wpEps p ε 0) * ((p + 1) * (φ x + δ) ^ p) *
              inner ℝ (grad3 φ x) (grad3 H.h x)) ≤
              chiCut' τ (H.h x) * |W x - wpEps p ε 0| * domRem x := by
            have habs := le_abs_self (-chiCut' τ (H.h x) * ((W x - wpEps p ε 0) *
              ((p + 1) * (φ x + δ) ^ p) * inner ℝ (grad3 φ x) (grad3 H.h x)))
            refine le_trans habs (le_of_eq ?_)
            simp only [domRem, abs_mul, abs_neg, abs_of_nonneg hc1_nn,
              abs_of_pos (show 0 < (p + 1) * (φ x + δ) ^ p by positivity)]
            ring
          exact le_trans h3 (mul_le_mul_of_nonneg_right h2 (by dsimp only [domRem]; positivity))
        · push Not at hlt
          rw [chiCut'_of_ge hτ0 hlt, Set.indicator_of_notMem (not_lt.mpr hlt)]; simp
      -- Anode remainder bound: `χ_τ'(1 - h) * W x * ... ≤ 3 (1/2 + ε)^(-c) * 1_{1 - τ < h} * domRem x`
      have hrem_a : chiCut' τ (1 - H.h x) * (W x * ((p + 1) * (φ x + δ) ^ p) *
            inner ℝ (grad3 φ x) (grad3 H.h x)) ≤
          (3 * (1 / 2 + ε) ^ (-c)) * Set.indicator {y | 1 - τ < H.h y} domRem x := by
        by_cases hlt : 1 - τ < H.h x
        · rw [Set.indicator_of_mem hlt]
          have h1 : W x ≤ (1 / 2 + ε) ^ (-c) * (1 - H.h x) :=
            wpEps_le_mul_one_sub hp0 hε (by linarith) (H.h_lt_one x hx).le
          have h2 : chiCut' τ (1 - H.h x) * W x ≤ 3 * (1 / 2 + ε) ^ (-c) := by
            calc chiCut' τ (1 - H.h x) * W x
                ≤ (3 / τ) * ((1 / 2 + ε) ^ (-c) * (1 - H.h x)) :=
                  mul_le_mul (chiCut'_le hτ0 (by linarith [H.h_lt_one x hx])) h1 hW0_x (by positivity)
              _ ≤ (3 / τ) * ((1 / 2 + ε) ^ (-c) * τ) := by
                  have : 1 - H.h x ≤ τ := by linarith
                  gcongr
              _ = 3 * (1 / 2 + ε) ^ (-c) := by field_simp [hτ0.ne']
          have h3 : chiCut' τ (1 - H.h x) * (W x * ((p + 1) * (φ x + δ) ^ p) *
              inner ℝ (grad3 φ x) (grad3 H.h x)) ≤
              chiCut' τ (1 - H.h x) * W x * domRem x := by
            have habs := le_abs_self (chiCut' τ (1 - H.h x) * (W x * ((p + 1) * (φ x + δ) ^ p) *
              inner ℝ (grad3 φ x) (grad3 H.h x)))
            refine le_trans habs (le_of_eq ?_)
            simp only [domRem, abs_mul, abs_of_nonneg hc2_nn, abs_of_nonneg hW0_x,
              abs_of_pos (show 0 < (p + 1) * (φ x + δ) ^ p by positivity)]
            ring
          exact le_trans h3 (mul_le_mul_of_nonneg_right h2 (by dsimp only [domRem]; positivity))
        · push Not at hlt
          rw [chiCut'_of_ge hτ0 (by linarith), Set.indicator_of_notMem (not_lt.mpr hlt)]; simp
      -- Anode main term bound
      have hanode_main : chiCut' τ (1 - H.h x) *
          ((φ x + δ) ^ (p + 1) * (H.h x + ε) ^ (-c) * ‖grad3 H.h x‖ ^ 2) ≤
          ((1 - τ + ε) ^ (-c) * (V + δ) ^ (p + 1)) * (chiCut' τ (1 - H.h x) * ‖grad3 H.h x‖ ^ 2) := by
        by_cases hlt : 1 - τ < H.h x
        · have hφ_le_V : φ x ≤ V := le_trans (hφ_le_Vh x (subset_closure hx))
            (mul_le_of_le_one_right hV.le (H.h_lt_one x hx).le)
          have hpow1 : (φ x + δ) ^ (p + 1) ≤ (V + δ) ^ (p + 1) :=
            Real.rpow_le_rpow hφ_pos.le (by linarith) (by linarith)
          have hpow2 : (H.h x + ε) ^ (-c) ≤ (1 - τ + ε) ^ (-c) := by
            rw [Real.rpow_neg hhe_pos.le, Real.rpow_neg (by linarith)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
              (Real.rpow_le_rpow (by linarith) (by linarith) hc0)
          have hprod : (φ x + δ) ^ (p + 1) * (H.h x + ε) ^ (-c) ≤
              (1 - τ + ε) ^ (-c) * (V + δ) ^ (p + 1) := by
            calc (φ x + δ) ^ (p + 1) * (H.h x + ε) ^ (-c)
                ≤ (V + δ) ^ (p + 1) * (1 - τ + ε) ^ (-c) :=
                  mul_le_mul hpow1 hpow2 (Real.rpow_nonneg hhe_pos.le _) (by positivity)
              _ = (1 - τ + ε) ^ (-c) * (V + δ) ^ (p + 1) := mul_comm _ _
          have hfac : 0 ≤ chiCut' τ (1 - H.h x) * ‖grad3 H.h x‖ ^ 2 := by positivity
          calc chiCut' τ (1 - H.h x) * ((φ x + δ) ^ (p + 1) * (H.h x + ε) ^ (-c) * ‖grad3 H.h x‖ ^ 2)
              = ((φ x + δ) ^ (p + 1) * (H.h x + ε) ^ (-c)) * (chiCut' τ (1 - H.h x) * ‖grad3 H.h x‖ ^ 2) := by ring
            _ ≤ ((1 - τ + ε) ^ (-c) * (V + δ) ^ (p + 1)) * (chiCut' τ (1 - H.h x) * ‖grad3 H.h x‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hprod hfac
        · push Not at hlt
          rw [chiCut'_of_ge hτ0 (by linarith)]; simp
      -- Cathode `c W U² / (h + ε)` term bound
      have hcath_c : chiCut' τ (H.h x) *
          ((c * W x * (φ x + δ) ^ (p + 1) / (H.h x + ε)) * ‖grad3 H.h x‖ ^ 2) ≤
          (c * (wpEps p ε 0 / ε) * (V * τ + δ) ^ (p + 1)) * (chiCut' τ (H.h x) * ‖grad3 H.h x‖ ^ 2) := by
        by_cases hlt : H.h x < τ
        · have hφ_le : φ x ≤ V * τ :=
            le_trans (hφ_le_Vh x (subset_closure hx)) (mul_le_mul_of_nonneg_left hlt.le hV.le)
          have hpow : (φ x + δ) ^ (p + 1) ≤ (V * τ + δ) ^ (p + 1) :=
            Real.rpow_le_rpow hφ_pos.le (by linarith) (by linarith)
          have hWdiv : W x / (H.h x + ε) ≤ wpEps p ε 0 / ε := by
            calc W x / (H.h x + ε) ≤ wpEps p ε 0 / (H.h x + ε) :=
                  div_le_div_of_nonneg_right hW_le0 hhe_pos.le
              _ ≤ wpEps p ε 0 / ε :=
                  div_le_div_of_nonneg_left (wpEps_nonneg hp0 hp1 hε le_rfl zero_le_one) hε
                    (by linarith [H.h_pos x hx])
          have hcoef : c * W x * (φ x + δ) ^ (p + 1) / (H.h x + ε) ≤
              c * (wpEps p ε 0 / ε) * (V * τ + δ) ^ (p + 1) := by
            have h1 : c * (W x / (H.h x + ε)) * (φ x + δ) ^ (p + 1) ≤
                c * (wpEps p ε 0 / ε) * (V * τ + δ) ^ (p + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hWdiv hc0) hpow (by positivity)
                (mul_nonneg hc0 (div_nonneg (wpEps_nonneg hp0 hp1 hε le_rfl zero_le_one) hε.le))
            linarith [show c * W x * (φ x + δ) ^ (p + 1) / (H.h x + ε) =
              c * (W x / (H.h x + ε)) * (φ x + δ) ^ (p + 1) by ring]
          have hfac : 0 ≤ chiCut' τ (H.h x) * ‖grad3 H.h x‖ ^ 2 := by positivity
          calc chiCut' τ (H.h x) * ((c * W x * (φ x + δ) ^ (p + 1) / (H.h x + ε)) * ‖grad3 H.h x‖ ^ 2)
              = (c * W x * (φ x + δ) ^ (p + 1) / (H.h x + ε)) * (chiCut' τ (H.h x) * ‖grad3 H.h x‖ ^ 2) := by ring
            _ ≤ (c * (wpEps p ε 0 / ε) * (V * τ + δ) ^ (p + 1)) * (chiCut' τ (H.h x) * ‖grad3 H.h x‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hcoef hfac
        · push Not at hlt
          rw [chiCut'_of_ge hτ0 hlt]; simp
      -- Two dropped nonpositive terms
      have hdrop1 : 0 ≤ chiCut' τ (H.h x) * ((φ x + δ) ^ (p + 1) * (H.h x + ε) ^ (-c) * ‖grad3 H.h x‖ ^ 2) := by
        positivity
      have hdrop2 : 0 ≤ chiCut' τ (1 - H.h x) *
          ((c * W x * (φ x + δ) ^ (p + 1) / (H.h x + ε)) * ‖grad3 H.h x‖ ^ 2) := by
        positivity
      linarith
    -- Integrate the pointwise upper bound over `D.Ω`
    have hInt_sign : IntegrableOn (fun x => chiCut' τ (H.h x) * ((p + 1) * (φ x + δ) ^ p) *
        inner ℝ (grad3 φ x) (grad3 H.h x)) D.Ω volume := by
      have hc : ContinuousOn (fun x => chiCut' τ (H.h x) * ((p + 1) * (φ x + δ) ^ p) *
          inner ℝ (grad3 φ x) (grad3 H.h x)) (closure D.Ω) :=
        (((contDiff_chiCut' hτ0).continuous.comp_continuousOn H.contOn_h).mul
          (continuousOn_const.mul hcont_p)).mul (hcontOn_grad_φ.inner H.contOn_grad_h)
      exact (hc.integrableOn_compact D.isCompact_closure_Ω).mono_set subset_closure
    have hInt_rc : IntegrableOn (Set.indicator {y | H.h y < τ} domRem) D.Ω volume := by
      have hopen : IsOpen {y ∈ D.Ω | H.h y < τ} :=
        (H.contOn_h.mono subset_closure).isOpen_inter_preimage D.isOpen_Ω isOpen_Iio
      refine (hdomRem_int.indicator hopen.measurableSet).congr_fun (fun x hx => ?_) D.isOpen_Ω.measurableSet
      by_cases hlt : H.h x < τ
      · simp [Set.indicator, hx, hlt]
      · simp [Set.indicator, hlt]
    have hInt_ra : IntegrableOn (Set.indicator {y | 1 - τ < H.h y} domRem) D.Ω volume := by
      have hopen : IsOpen {y ∈ D.Ω | 1 - τ < H.h y} :=
        (H.contOn_h.mono subset_closure).isOpen_inter_preimage D.isOpen_Ω isOpen_Ioi
      refine (hdomRem_int.indicator hopen.measurableSet).congr_fun (fun x hx => ?_) D.isOpen_Ω.measurableSet
      by_cases hlt : 1 - τ < H.h x
      · simp [Set.indicator, hx, hlt]
      · simp [Set.indicator, hlt]
    have hInt_ae : IntegrableOn (fun x => chiCut' τ (1 - H.h x) * ‖grad3 H.h x‖ ^ 2) D.Ω volume :=
      ((((contDiff_chiCut' hτ0).continuous.comp_continuousOn
        (continuousOn_const.sub H.contOn_h)).mul
        (H.contOn_grad_h.norm.pow 2)).integrableOn_compact D.isCompact_closure_Ω).mono_set
        subset_closure
    have hInt_ce : IntegrableOn (fun x => chiCut' τ (H.h x) * ‖grad3 H.h x‖ ^ 2) D.Ω volume :=
      ((((contDiff_chiCut' hτ0).continuous.comp_continuousOn H.contOn_h).mul
        (H.contOn_grad_h.norm.pow 2)).integrableOn_compact D.isCompact_closure_Ω).mono_set
        subset_closure
    have hI1 : IntegrableOn (fun x => (-wpEps p ε 0) * (chiCut' τ (H.h x) * ((p + 1) * (φ x + δ) ^ p) *
        inner ℝ (grad3 φ x) (grad3 H.h x))) D.Ω volume := hInt_sign.const_mul _
    have hI2 : IntegrableOn (fun x => (3 * ε ^ (-c)) * Set.indicator {y | H.h y < τ} domRem x)
        D.Ω volume := hInt_rc.const_mul _
    have hI3 : IntegrableOn (fun x => (3 * (1 / 2 + ε) ^ (-c)) * Set.indicator {y | 1 - τ < H.h y} domRem x)
        D.Ω volume := hInt_ra.const_mul _
    have hI4 : IntegrableOn (fun x => ((1 - τ + ε) ^ (-c) * (V + δ) ^ (p + 1)) *
        (chiCut' τ (1 - H.h x) * ‖grad3 H.h x‖ ^ 2)) D.Ω volume := hInt_ae.const_mul _
    have hI5 : IntegrableOn (fun x => (c * (wpEps p ε 0 / ε) * (V * τ + δ) ^ (p + 1)) *
        (chiCut' τ (H.h x) * ‖grad3 H.h x‖ ^ 2)) D.Ω volume := hInt_ce.const_mul _
    have hI12 : IntegrableOn (fun x =>
        (-wpEps p ε 0) * (chiCut' τ (H.h x) * ((p + 1) * (φ x + δ) ^ p) *
          inner ℝ (grad3 φ x) (grad3 H.h x)) +
        (3 * ε ^ (-c)) * Set.indicator {y | H.h y < τ} domRem x) D.Ω volume := hI1.add hI2
    have hI123 : IntegrableOn (fun x =>
        (-wpEps p ε 0) * (chiCut' τ (H.h x) * ((p + 1) * (φ x + δ) ^ p) *
          inner ℝ (grad3 φ x) (grad3 H.h x)) +
        (3 * ε ^ (-c)) * Set.indicator {y | H.h y < τ} domRem x +
        (3 * (1 / 2 + ε) ^ (-c)) * Set.indicator {y | 1 - τ < H.h y} domRem x) D.Ω volume :=
      hI12.add hI3
    have hI1234 : IntegrableOn (fun x =>
        (-wpEps p ε 0) * (chiCut' τ (H.h x) * ((p + 1) * (φ x + δ) ^ p) *
          inner ℝ (grad3 φ x) (grad3 H.h x)) +
        (3 * ε ^ (-c)) * Set.indicator {y | H.h y < τ} domRem x +
        (3 * (1 / 2 + ε) ^ (-c)) * Set.indicator {y | 1 - τ < H.h y} domRem x +
        ((1 - τ + ε) ^ (-c) * (V + δ) ^ (p + 1)) *
          (chiCut' τ (1 - H.h x) * ‖grad3 H.h x‖ ^ 2)) D.Ω volume := hI123.add hI4
    have hI12345 : IntegrableOn (fun x =>
        (-wpEps p ε 0) * (chiCut' τ (H.h x) * ((p + 1) * (φ x + δ) ^ p) *
          inner ℝ (grad3 φ x) (grad3 H.h x)) +
        (3 * ε ^ (-c)) * Set.indicator {y | H.h y < τ} domRem x +
        (3 * (1 / 2 + ε) ^ (-c)) * Set.indicator {y | 1 - τ < H.h y} domRem x +
        ((1 - τ + ε) ^ (-c) * (V + δ) ^ (p + 1)) *
          (chiCut' τ (1 - H.h x) * ‖grad3 H.h x‖ ^ 2) +
        (c * (wpEps p ε 0 / ε) * (V * τ + δ) ^ (p + 1)) *
          (chiCut' τ (H.h x) * ‖grad3 H.h x‖ ^ 2)) D.Ω volume := hI1234.add hI5
    have hIneg : IntegrableOn (fun x =>
        -((chiCut' τ (H.h x) - chiCut' τ (1 - H.h x)) * inner ℝ (grad3 H.h x) (F x))) D.Ω volume :=
      hInt_layer.neg
    have hmono := setIntegral_mono_on hIneg hI12345 D.isOpen_Ω.measurableSet hpt_neg_layer
    rw [integral_neg, integral_add hI1234 hI5, integral_add hI123 hI4, integral_add hI12 hI3,
      integral_add hI1 hI2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul,
      anode_layer_energy D hε₀ H hτ0 hτ1, cathode_layer_energy D hε₀ H hτ0 hτ1] at hmono
    have hsign_term : (-wpEps p ε 0) * ∫ x in D.Ω, chiCut' τ (H.h x) * ((p + 1) * (φ x + δ) ^ p) *
        inner ℝ (grad3 φ x) (grad3 H.h x) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (wpEps_nonneg hp0 hp1 hε le_rfl zero_le_one))
        (cathode_normal_sign_cutoff D H hcontOn_φ hcontDiff_φ hcontOn_grad_φ hφ_nonneg hφ_Γ₀
          hp0 hδ hτ0 hτ1)
    linarith [hβlhs_le, hgreen, hmono, hsign_term]
  -- Pass `τ_k = 1 / (k + 5) → 0` via dominated convergence
  refine ⟨hlhs_int, ?_⟩
  let τseq : ℕ → ℝ := fun k => 1 / (k + 5 : ℝ)
  have hτ_pos : ∀ k : ℕ, 0 < τseq k := fun k => by dsimp only [τseq]; positivity
  have hτ_le : ∀ k : ℕ, τseq k ≤ 1 / 5 := fun k => by
    dsimp only [τseq]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hτ_lim : Tendsto τseq atTop (𝓝 0) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : τseq = fun k : ℕ => (1 : ℝ) / ((k + 4 : ℕ) + 1 : ℝ) := by
      ext k; dsimp only [τseq]; push_cast; ring
    rw [h2]; exact h1.comp (tendsto_add_atTop_nat 4)
  have hlhs_tend : Tendsto (fun k : ℕ =>
      ∫ x in D.Ω, (chiCut (τseq k) (H.h x) * chiCut (τseq k) (1 - H.h x)) * lhs x)
      atTop (𝓝 (∫ x in D.Ω, lhs x)) := by
    refine tendsto_integral_of_dominated_convergence (bound := lhs) ?_ hlhs_int ?_ ?_
    · intro k
      have hβ_cont : ContinuousOn (fun y => chiCut (τseq k) (H.h y) * chiCut (τseq k) (1 - H.h y))
          (closure D.Ω) :=
        ((contDiff_chiCut (hτ_pos k)).continuous.comp_continuousOn H.contOn_h).mul
          ((contDiff_chiCut (hτ_pos k)).continuous.comp_continuousOn
            (continuousOn_const.sub H.contOn_h))
      exact ((hβ_cont.mono subset_closure).aestronglyMeasurable D.isOpen_Ω.measurableSet).mul
        hlhs_int.aestronglyMeasurable
    · intro k
      filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet] with x hx
      have h1 := chiCut_mem_Icc (hτ_pos k) (H.h_pos x hx).le
      have h2 := chiCut_mem_Icc (hτ_pos k) (show 0 ≤ 1 - H.h x by linarith [H.h_lt_one x hx])
      have hβ_nn : 0 ≤ chiCut (τseq k) (H.h x) * chiCut (τseq k) (1 - H.h x) := mul_nonneg h1.1 h2.1
      have hβ_le : chiCut (τseq k) (H.h x) * chiCut (τseq k) (1 - H.h x) ≤ 1 := by nlinarith
      rw [Real.norm_of_nonneg (mul_nonneg hβ_nn (hlhs_nonneg x hx))]
      exact mul_le_of_le_one_left (hlhs_nonneg x hx) hβ_le
    · filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet] with x hx
      have hlim_ev : ∀ᶠ k in atTop,
          (chiCut (τseq k) (H.h x) * chiCut (τseq k) (1 - H.h x)) * lhs x = lhs x := by
        have hm1 : ∀ᶠ k in atTop, τseq k < H.h x := hτ_lim.eventually (gt_mem_nhds (H.h_pos x hx))
        have hm2 : ∀ᶠ k in atTop, τseq k < 1 - H.h x :=
          hτ_lim.eventually (gt_mem_nhds (by linarith [H.h_lt_one x hx]))
        filter_upwards [hm1, hm2] with k hk1 hk2
        rw [chiCut_of_ge (hτ_pos k) hk1.le, chiCut_of_ge (hτ_pos k) hk2.le, mul_one, one_mul]
      exact tendsto_const_nhds.congr' (hlim_ev.mono fun _ hk => hk.symm)
  have hrc_tend : Tendsto (fun k : ℕ =>
      ∫ x in D.Ω, Set.indicator {y | H.h y < τseq k} domRem x) atTop (𝓝 0) := by
    rw [← integral_zero (μ := volume.restrict D.Ω) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (bound := domRem) ?_ hdomRem_int ?_ ?_
    · intro k
      have hopen : IsOpen {y ∈ D.Ω | H.h y < τseq k} :=
        (H.contOn_h.mono subset_closure).isOpen_inter_preimage D.isOpen_Ω isOpen_Iio
      have hInt_k : IntegrableOn (Set.indicator {y | H.h y < τseq k} domRem) D.Ω volume :=
        (hdomRem_int.indicator hopen.measurableSet).congr_fun (fun x hx => by
          by_cases hlt : H.h x < τseq k <;> simp [Set.indicator, hx, hlt]) D.isOpen_Ω.measurableSet
      exact hInt_k.aestronglyMeasurable
    · intro k
      filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet] with x hx
      have hnn : 0 ≤ domRem x := by
        have := hpos_cl x (subset_closure hx); dsimp only [domRem]; positivity
      by_cases hlt : H.h x < τseq k
      · rw [Set.indicator_of_mem hlt, Real.norm_of_nonneg hnn]
      · rw [Set.indicator_of_notMem hlt, norm_zero]; exact hnn
    · filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet] with x hx
      have hev : ∀ᶠ k in atTop, Set.indicator {y | H.h y < τseq k} domRem x = 0 := by
        filter_upwards [hτ_lim.eventually (gt_mem_nhds (H.h_pos x hx))] with k hk
        exact Set.indicator_of_notMem (not_lt.mpr hk.le) _
      exact tendsto_const_nhds.congr' (hev.mono fun _ hk => hk.symm)
  have hra_tend : Tendsto (fun k : ℕ =>
      ∫ x in D.Ω, Set.indicator {y | 1 - τseq k < H.h y} domRem x) atTop (𝓝 0) := by
    rw [← integral_zero (μ := volume.restrict D.Ω) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (bound := domRem) ?_ hdomRem_int ?_ ?_
    · intro k
      have hopen : IsOpen {y ∈ D.Ω | 1 - τseq k < H.h y} :=
        (H.contOn_h.mono subset_closure).isOpen_inter_preimage D.isOpen_Ω isOpen_Ioi
      have hInt_k : IntegrableOn (Set.indicator {y | 1 - τseq k < H.h y} domRem) D.Ω volume :=
        (hdomRem_int.indicator hopen.measurableSet).congr_fun (fun x hx => by
          by_cases hlt : 1 - τseq k < H.h x <;> simp [Set.indicator, hx, hlt]) D.isOpen_Ω.measurableSet
      exact hInt_k.aestronglyMeasurable
    · intro k
      filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet] with x hx
      have hnn : 0 ≤ domRem x := by
        have := hpos_cl x (subset_closure hx); dsimp only [domRem]; positivity
      by_cases hlt : 1 - τseq k < H.h x
      · rw [Set.indicator_of_mem hlt, Real.norm_of_nonneg hnn]
      · rw [Set.indicator_of_notMem hlt, norm_zero]; exact hnn
    · filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet] with x hx
      have hev : ∀ᶠ k in atTop, Set.indicator {y | 1 - τseq k < H.h y} domRem x = 0 := by
        filter_upwards [hτ_lim.eventually (gt_mem_nhds (show 0 < 1 - H.h x by linarith [H.h_lt_one x hx]))]
          with k hk
        exact Set.indicator_of_notMem (by show ¬(1 - τseq k < H.h x); linarith) _
      exact tendsto_const_nhds.congr' (hev.mono fun _ hk => hk.symm)
  have hrhs_tend : Tendsto (fun k : ℕ =>
      (3 * ε ^ (-c)) * (∫ x in D.Ω, Set.indicator {y | H.h y < τseq k} domRem x) +
      (3 * (1 / 2 + ε) ^ (-c)) * (∫ x in D.Ω, Set.indicator {y | 1 - τseq k < H.h y} domRem x) +
      (1 - τseq k + ε) ^ (-c) * (V + δ) ^ (p + 1) * (H.Cvac / ε₀) +
      c * (wpEps p ε 0 / ε) * (V * τseq k + δ) ^ (p + 1) * (H.Cvac / ε₀))
      atTop (𝓝 ((V + δ) ^ (p + 1) * ((1 + ε) ^ (-c) * (H.Cvac / ε₀)) +
        δ ^ (p + 1) * (c * (wpEps p ε 0 / ε) * (H.Cvac / ε₀)))) := by
    have ht1 : Tendsto (fun k : ℕ => (1 - τseq k + ε) ^ (-c)) atTop (𝓝 ((1 + ε) ^ (-c))) := by
      have hbase : Tendsto (fun k : ℕ => 1 - τseq k + ε) atTop (𝓝 (1 - 0 + ε)) :=
        ((tendsto_const_nhds.sub hτ_lim).add tendsto_const_nhds)
      rw [sub_zero] at hbase
      exact ((Real.continuousAt_rpow_const (1 + ε) (-c) (Or.inl h1e.ne')).tendsto).comp hbase
    have ht2 : Tendsto (fun k : ℕ => (V * τseq k + δ) ^ (p + 1)) atTop (𝓝 (δ ^ (p + 1))) := by
      have hbase : Tendsto (fun k : ℕ => V * τseq k + δ) atTop (𝓝 (V * 0 + δ)) :=
        ((tendsto_const_nhds.mul hτ_lim).add tendsto_const_nhds)
      rw [mul_zero, zero_add] at hbase
      exact ((Real.continuousAt_rpow_const δ (p + 1) (Or.inl hδ.ne')).tendsto).comp hbase
    have hcomb := (((hrc_tend.const_mul (3 * ε ^ (-c))).add
      (hra_tend.const_mul (3 * (1 / 2 + ε) ^ (-c)))).add
      ((ht1.mul_const ((V + δ) ^ (p + 1))).mul_const (H.Cvac / ε₀))).add
      ((ht2.const_mul (c * (wpEps p ε 0 / ε))).mul_const (H.Cvac / ε₀))
    convert hcomb using 1
    ring
  exact le_of_tendsto_of_tendsto' hlhs_tend hrhs_tend (fun k => hcut_bound (τseq k) (hτ_pos k) (hτ_le k))

/-- Proposition 1(1) (`eq:master-p`): for every `p ∈ [0, 1)`, exact integral of `wp p`,
bulk source integrability (and gradient-term integrability for `0 < p`), and the master 3D
deficit inequality (proved via Appendix A.1 smooth boundary-layer cutoffs with zero pointwise
normal-derivative sign hypotheses on `Γ₀`/`Γ₁`). -/
theorem prop_1_master_power_law (D : DiodeDomain) {ε₀ V : ℝ} (hε₀ : 0 < ε₀) (hV : 0 < V)
    (H : VacuumPotential D ε₀) {φ : Point3 → ℝ}
    (hcontOn_φ : ContinuousOn φ (closure D.Ω))
    (hcontDiff_φ : ContDiffOn ℝ 2 φ D.Ω)
    (hcontOn_grad_φ : ContinuousOn (grad3 φ) (closure D.Ω))
    (hφ_nonneg : ∀ x ∈ closure D.Ω, 0 ≤ φ x)
    (hlap_nonneg : ∀ x ∈ D.Ω, 0 ≤ laplacian3 φ x)
    (hφ_Γ₀ : ∀ x ∈ D.Γ₀, φ x = 0)
    (hφ_Γ₁_le : ∀ x ∈ D.Γ₁, φ x ≤ V)
    (hφ_ΓN : ∀ x ∈ D.ΓN, inner ℝ (grad3 φ x) (D.ν x) = 0)
    (hint_lap_φ : IntegrableOn (laplacian3 φ) D.Ω volume)
    (_hint_grad_sq_φ : IntegrableOn (fun x => ‖grad3 φ x‖ ^ 2) D.Ω volume)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (∫ t in (0 : ℝ)..1, wp p t) = (p + 1) / (2 * (1 - p)) ∧
    IntegrableOn (fun x => wp p (H.h x) * (φ x) ^ p * laplacian3 φ x) D.Ω volume ∧
    (0 < p → IntegrableOn (fun x => wp p (H.h x) * (H.h x) ^ 2 *
      ‖grad3 (fun y => (φ y) ^ ((p + 1) / 2) / H.h y) x‖ ^ 2) D.Ω volume) ∧
    (p + 1) * (∫ x in D.Ω, wp p (H.h x) * (φ x) ^ p * laplacian3 φ x) +
      (4 * p / (p + 1)) * (∫ x in D.Ω, wp p (H.h x) * (H.h x) ^ 2 *
        ‖grad3 (fun y => (φ y) ^ ((p + 1) / 2) / H.h y) x‖ ^ 2) ≤
      V ^ (p + 1) * (H.Cvac / ε₀) := by
  refine ⟨integral_wp_eq hp0 hp1, ?_⟩
  have hseq_tend : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1 : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun k => Set.mem_Ioi.mpr (by positivity))
  -- Check `0 ≤ h ≤ 1` on `closure D.Ω` by continuity
  have hh_nonneg_cl : ∀ x ∈ closure D.Ω, 0 ≤ H.h x := by
    intro x hx
    have hlim : Tendsto H.h (𝓝[D.Ω] x) (𝓝 (H.h x)) :=
      (H.contOn_h x hx).mono_left (nhdsWithin_mono x subset_closure)
    have : NeBot (𝓝[D.Ω] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun y hy => (H.h_pos y hy).le)
  have hh_le_one_cl : ∀ x ∈ closure D.Ω, H.h x ≤ 1 := by
    intro x hx
    have hlim : Tendsto H.h (𝓝[D.Ω] x) (𝓝 (H.h x)) :=
      (H.contOn_h x hx).mono_left (nhdsWithin_mono x subset_closure)
    have : NeBot (𝓝[D.Ω] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
    exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun y hy => (H.h_lt_one y hy).le)
  -- For each ε > 0, `W_ε = wpEps p ε ∘ h` and `η_ε = h + ε` satisfy `master_reg_bound_delta_cutoff`
  have hreg_eps : ∀ ε > 0,
      ∃ C_Γ₀ : ℝ, ∀ δ > 0,
        IntegrableOn (fun x =>
          wpEps p ε (H.h x) * ((p + 1) * (φ x) ^ p * laplacian3 φ x +
            (4 * p / (p + 1)) * (H.h x + ε) ^ 2 *
              ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / (H.h y + ε)) x‖ ^ 2)) D.Ω volume ∧
        ∫ x in D.Ω,
          wpEps p ε (H.h x) * ((p + 1) * (φ x) ^ p * laplacian3 φ x +
            (4 * p / (p + 1)) * (H.h x + ε) ^ 2 *
              ‖grad3 (fun y => (φ y + δ) ^ ((p + 1) / 2) / (H.h y + ε)) x‖ ^ 2) ≤
        (V + δ) ^ (p + 1) * ((1 + ε) ^ (-((4 * p) / (p + 1))) * (H.Cvac / ε₀)) +
          δ ^ (p + 1) * C_Γ₀ := fun ε hε =>
    master_reg_bound_delta_cutoff D hε₀ hV hp0 hp1 H hcontOn_φ hcontDiff_φ hcontOn_grad_φ
      hφ_nonneg hlap_nonneg hφ_Γ₀ hφ_Γ₁_le hφ_ΓN hint_lap_φ hε
  -- Now handle `p = 0` vs `0 < p` cleanly!
  by_cases hp_eq0 : p = 0
  · subst hp_eq0
    have hstep_eps0 : ∀ ε > 0,
        IntegrableOn (fun x => wpEps 0 ε (H.h x) * laplacian3 φ x) D.Ω volume ∧
        ∫ x in D.Ω, wpEps 0 ε (H.h x) * laplacian3 φ x ≤ H.Cvac / ε₀ * V := by
      intro ε hε
      rcases hreg_eps ε hε with ⟨C_Γ₀, hC⟩
      have h1 := hC 1 zero_lt_one
      have hsimp : (fun x => wpEps 0 ε (H.h x) * ((0 + 1 : ℝ) * (φ x) ^ (0 : ℝ) * laplacian3 φ x +
          4 * 0 / (0 + 1) * (H.h x + ε) ^ 2 *
            ‖grad3 (fun y => (φ y + 1) ^ (((0 : ℝ) + 1) / 2) / (H.h y + ε)) x‖ ^ 2)) =
          fun x => wpEps 0 ε (H.h x) * laplacian3 φ x := by
        ext x; simp
      have hInt0 : IntegrableOn (fun x => wpEps 0 ε (H.h x) * laplacian3 φ x) D.Ω volume := by
        rw [← hsimp]; exact h1.1
      refine ⟨hInt0, ?_⟩
      have hbound_all : ∀ k : ℕ, ∫ x in D.Ω, wpEps 0 ε (H.h x) * laplacian3 φ x ≤
          (V + 1 / (k + 1 : ℝ)) * (H.Cvac / ε₀) + (1 / (k + 1 : ℝ)) * C_Γ₀ := by
        intro k
        have hk := (hC (1 / (k + 1 : ℝ)) (by positivity)).2
        have hsimp' : (fun x => wpEps 0 ε (H.h x) * ((0 + 1 : ℝ) * (φ x) ^ (0 : ℝ) * laplacian3 φ x +
            4 * 0 / (0 + 1) * (H.h x + ε) ^ 2 *
              ‖grad3 (fun y => (φ y + 1 / (k + 1 : ℝ)) ^ (((0 : ℝ) + 1) / 2) / (H.h y + ε)) x‖ ^ 2)) =
            fun x => wpEps 0 ε (H.h x) * laplacian3 φ x := by
          ext x; simp
        rw [hsimp'] at hk
        simpa using hk
      have hlim : Tendsto (fun k : ℕ => (V + 1 / (k + 1 : ℝ)) * (H.Cvac / ε₀) +
          (1 / (k + 1 : ℝ)) * C_Γ₀) atTop (𝓝 (H.Cvac / ε₀ * V)) := by
        have h1' : Tendsto (fun k : ℕ => (V + 1 / (k + 1 : ℝ)) * (H.Cvac / ε₀) +
            (1 / (k + 1 : ℝ)) * C_Γ₀) atTop (𝓝 ((V + 0) * (H.Cvac / ε₀) + 0 * C_Γ₀)) :=
          (((tendsto_const_nhds (x := V)).add tendsto_one_div_add_atTop_nhds_zero_nat).mul_const
            (H.Cvac / ε₀)).add (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const C_Γ₀)
        simpa [mul_comm] using h1'
      exact ge_of_tendsto hlim (Eventually.of_forall hbound_all)
    have hfat0 := integrableOn_and_integral_le_of_tendsto_fatou D.isOpen_Ω.measurableSet
      (fn := fun k x => wpEps 0 (1 / (k + 1 : ℝ)) (H.h x) * laplacian3 φ x)
      (f := fun x => wp 0 (H.h x) * laplacian3 φ x)
      (Bn := fun _ => H.Cvac / ε₀ * V)
      (B := H.Cvac / ε₀ * V)
      (fun k => (hstep_eps0 (1 / (k + 1 : ℝ)) (by positivity)).1)
      (fun k x hx => mul_nonneg (wpEps_nonneg hp0 hp1 (by positivity)
        (hh_nonneg_cl x (subset_closure hx)) (hh_le_one_cl x (subset_closure hx))) (hlap_nonneg x hx))
      (fun x hx => mul_nonneg (wp_nonneg hp0 hp1 (H.h_pos x hx) (H.h_lt_one x hx).le) (hlap_nonneg x hx))
      (fun x hx => ((tendsto_wpEps (H.h_pos x hx)).comp hseq_tend).mul_const _)
      (fun k => (hstep_eps0 (1 / (k + 1 : ℝ)) (by positivity)).2)
      (by have := H.Cvac_pos; positivity)
      tendsto_const_nhds
    refine ⟨by simpa using hfat0.1, fun h => absurd rfl h.ne', ?_⟩
    simpa [mul_comm] using hfat0.2
  · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_eq0)
    -- Step A: Fix ε > 0, pass δ = 1/(k+1) → 0
    have hstep_eps : ∀ ε > 0,
        IntegrableOn (fun x =>
          wpEps p ε (H.h x) * ((p + 1) * (φ x) ^ p * laplacian3 φ x +
            (4 * p / (p + 1)) * (H.h x + ε) ^ 2 *
              ‖grad3 (fun y => (φ y) ^ ((p + 1) / 2) / (H.h y + ε)) x‖ ^ 2)) D.Ω volume ∧
        ∫ x in D.Ω,
          wpEps p ε (H.h x) * ((p + 1) * (φ x) ^ p * laplacian3 φ x +
            (4 * p / (p + 1)) * (H.h x + ε) ^ 2 *
              ‖grad3 (fun y => (φ y) ^ ((p + 1) / 2) / (H.h y + ε)) x‖ ^ 2) ≤
          V ^ (p + 1) * ((1 + ε) ^ (-((4 * p) / (p + 1))) * (H.Cvac / ε₀)) := by
      intro ε hε
      rcases hreg_eps ε hε with ⟨C_Γ₀, hC⟩
      have h1e : 0 < 1 + ε := by linarith
      exact integrableOn_and_integral_le_of_tendsto_fatou D.isOpen_Ω.measurableSet
        (fn := fun k x =>
          wpEps p ε (H.h x) * ((p + 1) * (φ x) ^ p * laplacian3 φ x +
            (4 * p / (p + 1)) * (H.h x + ε) ^ 2 *
              ‖grad3 (fun y => (φ y + 1 / (k + 1 : ℝ)) ^ ((p + 1) / 2) / (H.h y + ε)) x‖ ^ 2))
        (f := fun x =>
          wpEps p ε (H.h x) * ((p + 1) * (φ x) ^ p * laplacian3 φ x +
            (4 * p / (p + 1)) * (H.h x + ε) ^ 2 *
              ‖grad3 (fun y => (φ y) ^ ((p + 1) / 2) / (H.h y + ε)) x‖ ^ 2))
        (Bn := fun k => (V + 1 / (k + 1 : ℝ)) ^ (p + 1) *
          ((1 + ε) ^ (-((4 * p) / (p + 1))) * (H.Cvac / ε₀)) +
          (1 / (k + 1 : ℝ)) ^ (p + 1) * C_Γ₀)
        (B := V ^ (p + 1) * ((1 + ε) ^ (-((4 * p) / (p + 1))) * (H.Cvac / ε₀)))
        (fun k => (hC (1 / (k + 1 : ℝ)) (by positivity)).1)
        (fun k x hx => by
          have hW0 := wpEps_nonneg hp0 hp1 hε (hh_nonneg_cl x (subset_closure hx)) (hh_le_one_cl x (subset_closure hx))
          have hφ0 := hφ_nonneg x (subset_closure hx)
          have hlap0 := hlap_nonneg x hx
          positivity)
        (fun x hx => by
          have hW0 := wpEps_nonneg hp0 hp1 hε (hh_nonneg_cl x (subset_closure hx)) (hh_le_one_cl x (subset_closure hx))
          have hφ0 := hφ_nonneg x (subset_closure hx)
          have hlap0 := hlap_nonneg x hx
          positivity)
        (fun x hx => by
          have hg := (tendsto_grad3_rpow_div D.isOpen_Ω hcontDiff_φ (H.contDiff_h.add contDiffOn_const)
            (fun y hy => hφ_nonneg y (subset_closure hy))
            (fun y hy => by linarith [H.h_pos y hy])
            hp_pos hx).comp hseq_tend
          exact tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hg)))
        (fun k => (hC (1 / (k + 1 : ℝ)) (by positivity)).2)
        (by have := H.Cvac_pos; positivity)
        (by
          have h1 : Tendsto (fun k : ℕ => (V + 1 / (k + 1 : ℝ)) ^ (p + 1)) atTop
              (𝓝 ((V + 0) ^ (p + 1))) :=
            ((Real.continuous_rpow_const (by linarith)).continuousAt.tendsto).comp
              (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
          have h2 : Tendsto (fun k : ℕ => (1 / (k + 1 : ℝ)) ^ (p + 1)) atTop
              (𝓝 ((0 : ℝ) ^ (p + 1))) :=
            ((Real.continuous_rpow_const (by linarith)).continuousAt.tendsto).comp
              tendsto_one_div_add_atTop_nhds_zero_nat
          rw [add_zero] at h1
          rw [Real.zero_rpow (by linarith)] at h2
          simpa using (h1.mul_const _).add (h2.mul_const C_Γ₀))
    -- Step B: Pass ε = 1/(k+1) → 0
    have hfat_eps := integrableOn_and_integral_le_of_tendsto_fatou D.isOpen_Ω.measurableSet
      (fn := fun k x =>
        wpEps p (1 / (k + 1 : ℝ)) (H.h x) * ((p + 1) * (φ x) ^ p * laplacian3 φ x +
          (4 * p / (p + 1)) * (H.h x + 1 / (k + 1 : ℝ)) ^ 2 *
            ‖grad3 (fun y => (φ y) ^ ((p + 1) / 2) / (H.h y + 1 / (k + 1 : ℝ))) x‖ ^ 2))
      (f := fun x =>
        wp p (H.h x) * ((p + 1) * (φ x) ^ p * laplacian3 φ x +
          (4 * p / (p + 1)) * (H.h x) ^ 2 *
            ‖grad3 (fun y => (φ y) ^ ((p + 1) / 2) / H.h y) x‖ ^ 2))
      (Bn := fun k => V ^ (p + 1) * ((1 + 1 / (k + 1 : ℝ)) ^ (-((4 * p) / (p + 1))) * (H.Cvac / ε₀)))
      (B := V ^ (p + 1) * (H.Cvac / ε₀))
      (fun k => (hstep_eps (1 / (k + 1 : ℝ)) (by positivity)).1)
      (fun k x hx => by
        have hεk : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
        have hW0 := wpEps_nonneg hp0 hp1 hεk
          (hh_nonneg_cl x (subset_closure hx)) (hh_le_one_cl x (subset_closure hx))
        have hφ0 := hφ_nonneg x (subset_closure hx)
        have hlap0 := hlap_nonneg x hx
        positivity)
      (fun x hx => by
        have hW0 := wp_nonneg hp0 hp1 (H.h_pos x hx) (H.h_lt_one x hx).le
        have hφ0 := hφ_nonneg x (subset_closure hx)
        have hlap0 := hlap_nonneg x hx
        positivity)
      (fun x hx => by
        have hWlim : Tendsto (fun k : ℕ => wpEps p (1 / (k + 1 : ℝ)) (H.h x)) atTop (𝓝 (wp p (H.h x))) :=
          (tendsto_wpEps (H.h_pos x hx)).comp hseq_tend
        have hηlim : Tendsto (fun k : ℕ => H.h x + 1 / (k + 1 : ℝ)) atTop (𝓝 (H.h x)) := by
          simpa using (tendsto_const_nhds (x := H.h x)).add tendsto_one_div_add_atTop_nhds_zero_nat
        have hglim : Tendsto (fun k : ℕ =>
            ‖grad3 (fun y => (φ y) ^ ((p + 1) / 2) / (H.h y + 1 / (k + 1 : ℝ))) x‖ ^ 2)
            atTop (𝓝 (‖grad3 (fun y => (φ y) ^ ((p + 1) / 2) / H.h y) x‖ ^ 2)) :=
          (tendsto_grad3_rpow_div_eta (ηε := fun ε y => H.h y + ε) D.isOpen_Ω hcontDiff_φ
            (fun y hy => hφ_nonneg y (subset_closure hy)) H.contDiff_h H.h_pos
            (fun ε _ => H.contDiff_h.add contDiffOn_const)
            (fun ε hε y hy => by linarith [H.h_pos y hy])
            (fun y _ => by
              have h1 : Tendsto (fun ε : ℝ => H.h y + ε) (𝓝[>] 0) (𝓝 (H.h y + 0)) :=
                ((continuousAt_const.add continuousAt_id).tendsto).mono_left nhdsWithin_le_nhds
              simpa using h1)
            (fun y hy => by
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with ε _
              exact (grad3_add_const H.h ε (differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) H.contDiff_h hy)).symm)
            hp_pos hx).comp hseq_tend
        exact hWlim.mul (tendsto_const_nhds.add ((tendsto_const_nhds.mul (hηlim.pow 2)).mul hglim)))
      (fun k => (hstep_eps (1 / (k + 1 : ℝ)) (by positivity)).2)
      (by
        have hCvac := H.Cvac_pos
        exact mul_nonneg (Real.rpow_nonneg hV.le _) (div_nonneg hCvac.le hε₀.le))
      (by
        have hc : ContinuousAt (fun ε : ℝ => (1 + ε) ^ (-((4 * p) / (p + 1)))) 0 :=
          (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by change (1 : ℝ) + 0 ≠ 0; norm_num))
        have h1 := hc.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [add_zero, Real.one_rpow] using (tendsto_const_nhds.mul (h1.mul_const (H.Cvac / ε₀))))
    -- Split the sum into both integrable nonnegative summands
    have hsum_eq : (fun x =>
        wp p (H.h x) * ((p + 1) * (φ x) ^ p * laplacian3 φ x +
          (4 * p / (p + 1)) * (H.h x) ^ 2 *
            ‖grad3 (fun y => (φ y) ^ ((p + 1) / 2) / H.h y) x‖ ^ 2)) =
        fun x =>
          (p + 1) * (wp p (H.h x) * (φ x) ^ p * laplacian3 φ x) +
          (4 * p / (p + 1)) * (wp p (H.h x) * (H.h x) ^ 2 *
            ‖grad3 (fun y => (φ y) ^ ((p + 1) / 2) / H.h y) x‖ ^ 2) := by
      ext x; ring
    rw [hsum_eq] at hfat_eps
    have hmeas1 : AEStronglyMeasurable
        (fun x => (p + 1) * (wp p (H.h x) * (φ x) ^ p * laplacian3 φ x))
        (volume.restrict D.Ω) := by
      have hcont_wp : ContinuousOn (wp p) (Set.Ioi (0 : ℝ)) := by
        unfold wp
        split_ifs
        · exact Real.continuousOn_log.neg.mono (fun t ht => (Set.mem_Ioi.mp ht).ne')
        · exact (((continuousOn_id.rpow_const fun t ht => Or.inl (Set.mem_Ioi.mp ht).ne').sub
            continuousOn_const).div_const _)
      have hc1 : ContinuousOn (fun x => (p + 1) * (wp p (H.h x) * (φ x) ^ p)) D.Ω :=
        continuousOn_const.mul ((hcont_wp.comp (H.contOn_h.mono subset_closure) (fun x hx => H.h_pos x hx)).mul
          ((hcontOn_φ.mono subset_closure).rpow_const fun _ _ => Or.inr hp0))
      have h1 := (hc1.aestronglyMeasurable D.isOpen_Ω.measurableSet).mul hint_lap_φ.aestronglyMeasurable
      exact h1.congr (Eventually.of_forall fun x => by dsimp only [Pi.mul_apply]; ring)
    have hmeas2 : AEStronglyMeasurable
        (fun x => (4 * p / (p + 1)) * (wp p (H.h x) * (H.h x) ^ 2 *
          ‖grad3 (fun y => (φ y) ^ ((p + 1) / 2) / H.h y) x‖ ^ 2))
        (volume.restrict D.Ω) :=
      (hfat_eps.1.aestronglyMeasurable.sub hmeas1).congr
        (Eventually.of_forall fun x => by dsimp only [Pi.sub_apply]; ring)
    have ⟨hInt1_s, hInt2_s⟩ := integrableOn_left_right_of_add D.isOpen_Ω.measurableSet
      hmeas1 hmeas2
      (fun x hx => by
        have := wp_nonneg hp0 hp1 (H.h_pos x hx) (H.h_lt_one x hx).le
        have := hφ_nonneg x (subset_closure hx)
        have := hlap_nonneg x hx; positivity)
      (fun x hx => by
        have := wp_nonneg hp0 hp1 (H.h_pos x hx) (H.h_lt_one x hx).le; positivity)
      hfat_eps.1
    have hInt1 : IntegrableOn (fun x => wp p (H.h x) * (φ x) ^ p * laplacian3 φ x) D.Ω volume := by
      have hp1_ne : p + 1 ≠ 0 := by linarith
      exact IntegrableOn.congr_fun (hInt1_s.const_mul (p + 1)⁻¹)
        (fun x _ => by field_simp) D.isOpen_Ω.measurableSet
    have hInt2 : IntegrableOn (fun x => wp p (H.h x) * (H.h x) ^ 2 *
        ‖grad3 (fun y => (φ y) ^ ((p + 1) / 2) / H.h y) x‖ ^ 2) D.Ω volume := by
      have hc_ne : 4 * p / (p + 1) ≠ 0 := by positivity
      exact IntegrableOn.congr_fun (hInt2_s.const_mul (4 * p / (p + 1))⁻¹)
        (fun x _ => by field_simp) D.isOpen_Ω.measurableSet
    refine ⟨hInt1, fun _ => hInt2, ?_⟩
    have hsplit := hfat_eps.2
    rw [integral_add hInt1_s hInt2_s, integral_const_mul, integral_const_mul] at hsplit
    exact hsplit

/-- Proposition 1(1) specialization at `p = 1/2` (`eq:master-half`):
`∫_Ω (h^(-1/3) - 1) √φ Δφ + (8/9) ∫_Ω (h^(-1/3) - 1) h² ‖∇(φ^{3/4}/h)‖² ≤ (2/9) V^{3/2} C_vac / ε₀`. -/
theorem prop_1_master_half (D : DiodeDomain) {ε₀ V : ℝ} (hε₀ : 0 < ε₀) (hV : 0 < V)
    (H : VacuumPotential D ε₀) {φ : Point3 → ℝ}
    (hcontOn_φ : ContinuousOn φ (closure D.Ω))
    (hcontDiff_φ : ContDiffOn ℝ 2 φ D.Ω)
    (hcontOn_grad_φ : ContinuousOn (grad3 φ) (closure D.Ω))
    (hφ_nonneg : ∀ x ∈ closure D.Ω, 0 ≤ φ x)
    (hlap_nonneg : ∀ x ∈ D.Ω, 0 ≤ laplacian3 φ x)
    (hφ_Γ₀ : ∀ x ∈ D.Γ₀, φ x = 0)
    (hφ_Γ₁_le : ∀ x ∈ D.Γ₁, φ x ≤ V)
    (hφ_ΓN : ∀ x ∈ D.ΓN, inner ℝ (grad3 φ x) (D.ν x) = 0)
    (hint_lap_φ : IntegrableOn (laplacian3 φ) D.Ω volume)
    (hint_grad_sq_φ : IntegrableOn (fun x => ‖grad3 φ x‖ ^ 2) D.Ω volume) :
    IntegrableOn (fun x => ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * Real.sqrt (φ x) * laplacian3 φ x)
      D.Ω volume ∧
    IntegrableOn (fun x => ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (H.h x) ^ 2 *
      ‖grad3 (fun y => (φ y) ^ ((3 : ℝ) / 4) / H.h y) x‖ ^ 2) D.Ω volume ∧
    (∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * Real.sqrt (φ x) * laplacian3 φ x) +
      (8 / 9 : ℝ) * (∫ x in D.Ω, ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (H.h x) ^ 2 *
        ‖grad3 (fun y => (φ y) ^ ((3 : ℝ) / 4) / H.h y) x‖ ^ 2) ≤
      (2 / 9 : ℝ) * V ^ ((3 : ℝ) / 2) * (H.Cvac / ε₀) := by
  have ⟨_, hI1, hI2_imp, hineq⟩ := prop_1_master_power_law D hε₀ hV H
    hcontOn_φ hcontDiff_φ hcontOn_grad_φ hφ_nonneg hlap_nonneg hφ_Γ₀ hφ_Γ₁_le hφ_ΓN
    hint_lap_φ hint_grad_sq_φ (p := 1 / 2) (by norm_num) (by norm_num)
  have hI2 := hI2_imp (by norm_num)
  have hwp_half : ∀ t : ℝ, wp (1 / 2) t = 3 * (t ^ (-(1 : ℝ) / 3) - 1) := fun t => by
    unfold wp
    rw [ite_eq_right (by norm_num : (1 / 2 : ℝ) ≠ 1 / 3)]
    have h1 : (3 * (1 / 2 : ℝ) - 1) / ((1 / 2 : ℝ) + 1) = (1 : ℝ) / 3 := by norm_num
    rw [h1]
    have h2 : -((1 : ℝ) / 3) = -(1 : ℝ) / 3 := by ring
    rw [h2]; ring
  have h1_eq : (fun x => wp (1 / 2) (H.h x) * (φ x) ^ ((1 : ℝ) / 2) * laplacian3 φ x) =
      fun x => 3 * (((H.h x) ^ (-(1 : ℝ) / 3) - 1) * Real.sqrt (φ x) * laplacian3 φ x) := by
    ext x; rw [hwp_half, ← Real.sqrt_eq_rpow]; ring
  have h2_eq : (fun x => wp (1 / 2) (H.h x) * (H.h x) ^ 2 *
      ‖grad3 (fun y => (φ y) ^ (((1 : ℝ) / 2 + 1) / 2) / H.h y) x‖ ^ 2) =
      fun x => 3 * (((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (H.h x) ^ 2 *
        ‖grad3 (fun y => (φ y) ^ ((3 : ℝ) / 4) / H.h y) x‖ ^ 2) := by
    ext x; rw [hwp_half]; norm_num; ring
  rw [h1_eq] at hI1 hineq
  rw [h2_eq] at hI2 hineq
  have hInt1 : IntegrableOn
      (fun x => ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * Real.sqrt (φ x) * laplacian3 φ x) D.Ω volume :=
    IntegrableOn.congr_fun (hI1.const_mul (1 / 3 : ℝ)) (fun x _ => by ring) D.isOpen_Ω.measurableSet
  have hInt2 : IntegrableOn
      (fun x => ((H.h x) ^ (-(1 : ℝ) / 3) - 1) * (H.h x) ^ 2 *
        ‖grad3 (fun y => (φ y) ^ ((3 : ℝ) / 4) / H.h y) x‖ ^ 2) D.Ω volume :=
    IntegrableOn.congr_fun (hI2.const_mul (1 / 3 : ℝ)) (fun x _ => by ring) D.isOpen_Ω.measurableSet
  refine ⟨hInt1, hInt2, ?_⟩
  rw [integral_const_mul, integral_const_mul] at hineq
  have h32 : (1 / 2 : ℝ) + 1 = (3 : ℝ) / 2 := by norm_num
  rw [h32] at hineq
  linarith

end SpaceChargeLaw



