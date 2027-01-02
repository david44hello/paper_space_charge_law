-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SpaceChargeLaw.Defs.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lemma 1: Automatic Nonnegativity, Maximum Principle, Pointwise Kinetic Bounds, and Equipotential Flux
-/

@[expose] public section

namespace SpaceChargeLaw

open MeasureTheory Filter Topology BigOperators
open scoped ContDiff

/-! ### Helper calculus lemmas for `partial3`, `grad3`, `laplacian3`, `div3` -/

lemma grad3_apply (f : Point3 → ℝ) (x : Point3) (i : Fin 3) :
    grad3 f x i = partial3 i f x := rfl

lemma inner_grad3_eq_sum (f g : Point3 → ℝ) (x : Point3) :
    inner ℝ (grad3 f x) (grad3 g x) = ∑ i : Fin 3, partial3 i f x * partial3 i g x := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  change grad3 g x i * grad3 f x i = partial3 i f x * partial3 i g x
  rw [grad3_apply, grad3_apply, mul_comm]

lemma norm_sq_grad3_eq_sum (f : Point3 → ℝ) (x : Point3) :
    ‖grad3 f x‖ ^ 2 = ∑ i : Fin 3, (partial3 i f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_grad3_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma inner_grad3_vec_eq_sum (f : Point3 → ℝ) (v : Point3) (x : Point3) :
    inner ℝ (grad3 f x) v = ∑ i : Fin 3, partial3 i f x * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  change v i * grad3 f x i = partial3 i f x * v i
  rw [grad3_apply, mul_comm]

lemma partial3_neg (i : Fin 3) (f : Point3 → ℝ) (x : Point3) :
    partial3 i (fun y => -f y) x = -partial3 i f x := by
  simp [partial3]

lemma grad3_neg (f : Point3 → ℝ) (x : Point3) :
    grad3 (fun y => -f y) x = -grad3 f x := by
  ext i
  simp [grad3, partial3_neg]

lemma laplacian3_neg (f : Point3 → ℝ) (x : Point3) :
    laplacian3 (fun y => -f y) x = -laplacian3 f x := by
  unfold laplacian3
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfun : partial3 i (fun y => -f y) = fun y => -partial3 i f y := by
    ext y; exact partial3_neg i f y
  rw [hfun, partial3_neg]

lemma partial3_const_mul (i : Fin 3) (c : ℝ) (f : Point3 → ℝ) {x : Point3}
    (hf : DifferentiableAt ℝ f x) :
    partial3 i (fun y => c * f y) x = c * partial3 i f x := by
  unfold partial3
  have h : fderiv ℝ (fun y => c * f y) x = c • fderiv ℝ f x :=
    (hf.hasFDerivAt.const_mul c).fderiv
  rw [h]
  simp

lemma grad3_const_mul (c : ℝ) (f : Point3 → ℝ) {x : Point3}
    (hf : DifferentiableAt ℝ f x) :
    grad3 (fun y => c * f y) x = c • grad3 f x := by
  ext i
  simp [grad3, partial3_const_mul i c f hf]

lemma partial3_sub (i : Fin 3) (f g : Point3 → ℝ) {x : Point3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partial3 i (fun y => f y - g y) x = partial3 i f x - partial3 i g x := by
  unfold partial3
  have h : fderiv ℝ (fun y => f y - g y) x = fderiv ℝ f x - fderiv ℝ g x :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  rw [h]
  simp

lemma grad3_sub (f g : Point3 → ℝ) {x : Point3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    grad3 (fun y => f y - g y) x = grad3 f x - grad3 g x := by
  ext i
  simp [grad3, partial3_sub i f g hf hg]

lemma partial3_add (i : Fin 3) (f g : Point3 → ℝ) {x : Point3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partial3 i (fun y => f y + g y) x = partial3 i f x + partial3 i g x := by
  unfold partial3
  have h : fderiv ℝ (fun y => f y + g y) x = fderiv ℝ f x + fderiv ℝ g x :=
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  rw [h]
  simp

lemma partial3_const (i : Fin 3) (c : ℝ) (x : Point3) :
    partial3 i (fun _ => c) x = 0 := by
  simp [partial3]

lemma partial3_add_const (i : Fin 3) (f : Point3 → ℝ) (c : ℝ) {x : Point3}
    (hf : DifferentiableAt ℝ f x) :
    partial3 i (fun y => f y + c) x = partial3 i f x := by
  rw [partial3_add i f (fun _ => c) hf (differentiableAt_const c), partial3_const, add_zero]

lemma grad3_add_const (f : Point3 → ℝ) (c : ℝ) {x : Point3}
    (hf : DifferentiableAt ℝ f x) :
    grad3 (fun y => f y + c) x = grad3 f x := by
  ext i
  simp [grad3, partial3_add_const i f c hf]

lemma partial3_mul (i : Fin 3) (f g : Point3 → ℝ) {x : Point3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partial3 i (fun y => f y * g y) x = partial3 i f x * g x + f x * partial3 i g x := by
  unfold partial3
  have h : fderiv ℝ (fun y => f y * g y) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  rw [h]
  simp [mul_comm, add_comm]

lemma partial3_comp_real (i : Fin 3) {g : ℝ → ℝ} {h : Point3 → ℝ} {x : Point3} {g' : ℝ}
    (hg : HasDerivAt g g' (h x)) (hh : DifferentiableAt ℝ h x) :
    partial3 i (fun y => g (h y)) x = g' * partial3 i h x := by
  unfold partial3
  have hcomp : HasFDerivAt (fun y => g (h y)) (g' • fderiv ℝ h x) x :=
    hg.comp_hasFDerivAt x hh.hasFDerivAt
  rw [hcomp.fderiv]
  simp

lemma partial3_div (i : Fin 3) (f g : Point3 → ℝ) {x : Point3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) :
    partial3 i (fun y => f y / g y) x =
      (partial3 i f x * g x - f x * partial3 i g x) / (g x) ^ 2 := by
  have hfun : (fun y => f y / g y) = fun y => f y * (g y)⁻¹ := by
    ext y; exact div_eq_mul_inv (f y) (g y)
  have hinv : DifferentiableAt ℝ (fun y => (g y)⁻¹) x := hg.inv hg0
  have hinv_p : partial3 i (fun y => (g y)⁻¹) x = -(partial3 i g x) / (g x) ^ 2 := by
    have hd : HasDerivAt (fun t : ℝ => t⁻¹) (-(g x ^ 2)⁻¹) (g x) := hasDerivAt_inv hg0
    rw [partial3_comp_real i hd hg]
    ring
  rw [hfun, partial3_mul i f (fun y => (g y)⁻¹) hf hinv, hinv_p]
  field_simp
  ring

lemma contDiffOn_partial3 {Ω : Set Point3} (hΩ : IsOpen Ω) {f : Point3 → ℝ}
    (hf : ContDiffOn ℝ 2 f Ω) (i : Fin 3) :
    ContDiffOn ℝ 1 (partial3 i f) Ω := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) Ω := by
    have h2 : ContDiffOn ℝ 1 (fderivWithin ℝ f Ω) Ω :=
      hf.fderivWithin hΩ.uniqueDiffOn (by decide)
    refine h2.congr fun x hx => ?_
    exact (fderivWithin_of_isOpen hΩ hx).symm
  exact (ContinuousLinearMap.apply ℝ ℝ (e3 i)).contDiff.comp_contDiffOn h1

lemma contDiffOn_grad3 {Ω : Set Point3} (hΩ : IsOpen Ω) {f : Point3 → ℝ}
    (hf : ContDiffOn ℝ 2 f Ω) :
    ContDiffOn ℝ 1 (grad3 f) Ω := by
  have hpi : ContDiffOn ℝ 1 (fun x (i : Fin 3) => partial3 i f x) Ω :=
    contDiffOn_pi.mpr fun i => contDiffOn_partial3 hΩ hf i
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn hpi

lemma differentiableAt_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set Point3} (hΩ : IsOpen Ω) {n : WithTop ℕ∞}
    (hn : n ≠ 0) {f : Point3 → E} (hf : ContDiffOn ℝ n f Ω) {x : Point3} (hx : x ∈ Ω) :
    DifferentiableAt ℝ f x :=
  (hf.differentiableOn hn x hx).differentiableAt (hΩ.mem_nhds hx)

lemma partial3_congr_nhds (i : Fin 3) {f g : Point3 → ℝ} {x : Point3} (h : f =ᶠ[𝓝 x] g) :
    partial3 i f x = partial3 i g x := by
  unfold partial3
  rw [h.fderiv_eq]

lemma laplacian3_const_mul {Ω : Set Point3} (hΩ : IsOpen Ω) (c : ℝ) {f : Point3 → ℝ}
    (hf : ContDiffOn ℝ 2 f Ω) {x : Point3} (hx : x ∈ Ω) :
    laplacian3 (fun y => c * f y) x = c * laplacian3 f x := by
  unfold laplacian3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : partial3 i (fun y => c * f y) =ᶠ[𝓝 x] fun y => c * partial3 i f y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact partial3_const_mul i c f (differentiableAt_of_contDiffOn hΩ (by decide) hf hy)
  have hdiff : DifferentiableAt ℝ (partial3 i f) x :=
    differentiableAt_of_contDiffOn hΩ (by decide) (contDiffOn_partial3 hΩ hf i) hx
  rw [partial3_congr_nhds i heq, partial3_const_mul i c (partial3 i f) hdiff]

lemma laplacian3_add_const {Ω : Set Point3} (hΩ : IsOpen Ω) (c : ℝ) {f : Point3 → ℝ}
    (hf : ContDiffOn ℝ 2 f Ω) {x : Point3} (hx : x ∈ Ω) :
    laplacian3 (fun y => f y + c) x = laplacian3 f x := by
  unfold laplacian3
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : partial3 i (fun y => f y + c) =ᶠ[𝓝 x] partial3 i f := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact partial3_add_const i f c (differentiableAt_of_contDiffOn hΩ (by decide) hf hy)
  exact partial3_congr_nhds i heq

lemma laplacian3_sub {Ω : Set Point3} (hΩ : IsOpen Ω) {f g : Point3 → ℝ}
    (hf : ContDiffOn ℝ 2 f Ω) (hg : ContDiffOn ℝ 2 g Ω) {x : Point3} (hx : x ∈ Ω) :
    laplacian3 (fun y => f y - g y) x = laplacian3 f x - laplacian3 g x := by
  unfold laplacian3
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : partial3 i (fun y => f y - g y) =ᶠ[𝓝 x] fun y => partial3 i f y - partial3 i g y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact partial3_sub i f g
      (differentiableAt_of_contDiffOn hΩ (by decide) hf hy)
      (differentiableAt_of_contDiffOn hΩ (by decide) hg hy)
  have hdf : DifferentiableAt ℝ (partial3 i f) x :=
    differentiableAt_of_contDiffOn hΩ (by decide) (contDiffOn_partial3 hΩ hf i) hx
  have hdg : DifferentiableAt ℝ (partial3 i g) x :=
    differentiableAt_of_contDiffOn hΩ (by decide) (contDiffOn_partial3 hΩ hg i) hx
  rw [partial3_congr_nhds i heq, partial3_sub i (partial3 i f) (partial3 i g) hdf hdg]

lemma grad3_comp_real {g : ℝ → ℝ} {h : Point3 → ℝ} {x : Point3} {g' : ℝ}
    (hg : HasDerivAt g g' (h x)) (hh : DifferentiableAt ℝ h x) :
    grad3 (fun y => g (h y)) x = g' • grad3 h x := by
  ext i
  simp [grad3, partial3_comp_real i hg hh]

lemma differentiableAt_coord (i : Fin 3) {F : Point3 → Point3} {x : Point3}
    (hF : DifferentiableAt ℝ F x) : DifferentiableAt ℝ (fun y => F y i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hF

lemma div3_smul {g : Point3 → ℝ} {F : Point3 → Point3} {x : Point3}
    (hg : DifferentiableAt ℝ g x) (hF : DifferentiableAt ℝ F x) :
    div3 (fun y => g y • F y) x = inner ℝ (grad3 g x) (F x) + g x * div3 F x := by
  unfold div3
  rw [inner_grad3_vec_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hFi : DifferentiableAt ℝ (fun y => F y i) x := differentiableAt_coord i hF
  have hmul : (fun y => (g y • F y) i) = fun y => g y * F y i := by
    ext y; simp
  rw [hmul, partial3_mul i g (fun y => F y i) hg hFi]

lemma div3_add {F G : Point3 → Point3} {x : Point3}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    div3 (fun y => F y + G y) x = div3 F x + div3 G x := by
  unfold div3
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsum : (fun y => (F y + G y) i) = fun y => F y i + G y i := by
    ext y; simp
  rw [hsum, partial3_add i _ _ (differentiableAt_coord i hF) (differentiableAt_coord i hG)]

lemma div3_sub {F G : Point3 → Point3} {x : Point3}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    div3 (fun y => F y - G y) x = div3 F x - div3 G x := by
  unfold div3
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : (fun y => (F y - G y) i) = fun y => F y i - G y i := by
    ext y; simp
  rw [hsub, partial3_sub i _ _ (differentiableAt_coord i hF) (differentiableAt_coord i hG)]

lemma div3_grad3 (f : Point3 → ℝ) (x : Point3) :
    div3 (grad3 f) x = laplacian3 f x := by
  unfold div3 laplacian3
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (fun y => grad3 f y i) = partial3 i f := by
    ext y; rfl
  rw [this]

lemma tendsto_inner_grad3_of_continuousOn {D : DiodeDomain} {u : Point3 → ℝ}
    (hcont : ContinuousOn (grad3 u) (closure D.Ω)) {x : Point3} (hx : x ∈ D.ΓN)
    (hzero : inner ℝ (grad3 u x) (D.ν x) = 0) :
    Tendsto (fun y => inner ℝ (grad3 u y) (D.ν x)) (𝓝[D.Ω] x) (𝓝 0) := by
  have h1 : Tendsto (grad3 u) (𝓝[closure D.Ω] x) (𝓝 (grad3 u x)) :=
    hcont x (D.ΓN_sub hx)
  have h2 : Tendsto (grad3 u) (𝓝[D.Ω] x) (𝓝 (grad3 u x)) :=
    h1.mono_left (nhdsWithin_mono x subset_closure)
  have h3 : Tendsto (fun y => inner ℝ (grad3 u y) (D.ν x)) (𝓝[D.Ω] x)
      (𝓝 (inner ℝ (grad3 u x) (D.ν x))) :=
    (continuous_id.inner continuous_const).continuousAt.tendsto.comp h2
  rwa [hzero] at h3

/-! ### Lemma 1(i): Automatic Nonnegativity and Vacuum Upper Bound -/

/-- Lemma 1(i) (non-relativistic): `0 ≤ φ ≤ V h` on `closure D.Ω`. -/
theorem lem_1_nonrel_potential_bounds (D : DiodeDomain) (P : PhysicalParams)
    (H : VacuumPotential D P.ε₀) (F : ColdKineticFlow D P) :
    ∀ x ∈ closure D.Ω, 0 ≤ F.φ x ∧ F.φ x ≤ P.V * H.h x := by
  have hφ_nonneg : ∀ x ∈ closure D.Ω, 0 ≤ F.φ x := by
    have hle := D.weak_max_principle (fun y => -F.φ y)
      F.contOn_φ.neg F.contDiff_φ.neg
      (fun x hx hpos => by
        have hlt : F.φ x < 0 := by linarith
        have hcap := F.energy_cap x hx
        have hzero : F.f x Set.univ = 0 := by
          have hempty : ∀ᵐ v ∂(F.f x), False := by
            filter_upwards [hcap] with v hv
            have hm0 : 0 ≤ P.m := P.hm.le
            have h0 : 0 ≤ (1 / 2 : ℝ) * P.m * ‖v‖ ^ 2 := by positivity
            have hneg : P.e * F.φ x < 0 := mul_neg_of_pos_of_neg P.he hlt
            linarith
          have h1 : F.f x {v : Point3 | ¬False} = 0 := ae_iff.mp hempty
          simpa using h1
        have hn0 : F.n x = 0 := by rw [F.n_eq x hx, hzero]; simp
        have hlap : laplacian3 F.φ x = 0 := by rw [F.gauss_law x hx, hn0, mul_zero]
        rw [laplacian3_neg, hlap, neg_zero])
      (fun x hx => by rw [F.φ_Γ₀ x hx]; norm_num)
      (fun x hx => by rw [F.φ_Γ₁ x hx]; linarith [P.hV])
      (fun x hx => by
        have hlim := tendsto_inner_grad3_of_continuousOn F.contOn_grad_φ hx (F.φ_ΓN x hx)
        have hneg : Tendsto (fun y => -(inner ℝ (grad3 F.φ y) (D.ν x))) (𝓝[D.Ω] x) (𝓝 (-0)) :=
          hlim.neg
        rw [neg_zero] at hneg
        refine hneg.congr fun y => ?_
        rw [grad3_neg, inner_neg_left])
    intro x hx
    linarith [hle x hx]
  have hφ_le : ∀ x ∈ closure D.Ω, F.φ x ≤ P.V * H.h x := by
    have hle := D.weak_max_principle (fun y => F.φ y - P.V * H.h y)
      (F.contOn_φ.sub (continuousOn_const.mul H.contOn_h))
      (F.contDiff_φ.sub (contDiffOn_const.mul H.contDiff_h))
      (fun x hx _ => by
        rw [laplacian3_sub D.isOpen_Ω F.contDiff_φ (contDiffOn_const.mul H.contDiff_h) hx,
          laplacian3_const_mul D.isOpen_Ω P.V H.contDiff_h hx, H.harmonic_h x hx, mul_zero,
          sub_zero, F.gauss_law x hx, F.n_eq x hx]
        have hratio : 0 ≤ P.e / P.ε₀ := div_nonneg P.he.le P.hε₀.le
        exact mul_nonneg hratio ENNReal.toReal_nonneg)
      (fun x hx => by rw [F.φ_Γ₀ x hx, H.h_Γ₀ x hx]; ring_nf; rfl)
      (fun x hx => by rw [F.φ_Γ₁ x hx, H.h_Γ₁ x hx]; ring_nf; rfl)
      (fun x hx => by
        have h1 := tendsto_inner_grad3_of_continuousOn F.contOn_grad_φ hx (F.φ_ΓN x hx)
        have h2 := tendsto_inner_grad3_of_continuousOn H.contOn_grad_h hx (H.h_ΓN x hx)
        have hsub : Tendsto
            (fun y => inner ℝ (grad3 F.φ y) (D.ν x) - P.V * inner ℝ (grad3 H.h y) (D.ν x))
            (𝓝[D.Ω] x) (𝓝 (0 - P.V * 0)) := h1.sub (h2.const_mul P.V)
        rw [mul_zero, sub_zero] at hsub
        refine hsub.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hdφ := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) F.contDiff_φ hy
        have hdh := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) H.contDiff_h hy
        rw [grad3_sub F.φ (fun z => P.V * H.h z) hdφ (hdh.const_mul P.V),
          grad3_const_mul P.V H.h hdh, inner_sub_left, inner_smul_left]
        simp)
    intro x hx
    linarith [hle x hx]
  intro x hx
  exact ⟨hφ_nonneg x hx, hφ_le x hx⟩

/-- Lemma 1(i) (relativistic): `0 ≤ φ ≤ V h` on `closure D.Ω`. -/
theorem lem_1_rel_potential_bounds (D : DiodeDomain) (P : PhysicalParams) (c : ℝ)
    (H : VacuumPotential D P.ε₀) (F : RelKineticFlow D P c) :
    ∀ x ∈ closure D.Ω, 0 ≤ F.φ x ∧ F.φ x ≤ P.V * H.h x := by
  have hφ_nonneg : ∀ x ∈ closure D.Ω, 0 ≤ F.φ x := by
    have hle := D.weak_max_principle (fun y => -F.φ y)
      F.contOn_φ.neg F.contDiff_φ.neg
      (fun x hx hpos => by
        have hlt : F.φ x < 0 := by linarith
        have hcap := F.energy_cap x hx
        have hzero : F.f x Set.univ = 0 := by
          have hempty : ∀ᵐ p ∂(F.f x), False := by
            filter_upwards [hcap] with p hp
            have hγ : 1 ≤ relGamma P.m c p := by
              unfold relGamma
              have hdiv0 : 0 ≤ ‖p‖ ^ 2 / (P.m * c) ^ 2 := by positivity
              have h1 : (1 : ℝ) ≤ 1 + ‖p‖ ^ 2 / (P.m * c) ^ 2 := by linarith
              calc (1 : ℝ) = Real.sqrt 1 := by simp
                _ ≤ Real.sqrt (1 + ‖p‖ ^ 2 / (P.m * c) ^ 2) := Real.sqrt_le_sqrt h1
            have h0 : 0 ≤ (relGamma P.m c p - 1) * P.m * c ^ 2 := by
              have hsub : 0 ≤ relGamma P.m c p - 1 := by linarith
              have hm0 : 0 ≤ P.m := P.hm.le
              have hc0 : 0 ≤ c := F.hc.le
              positivity
            have hneg : P.e * F.φ x < 0 := mul_neg_of_pos_of_neg P.he hlt
            linarith
          have h1 : F.f x {p : Point3 | ¬False} = 0 := ae_iff.mp hempty
          simpa using h1
        have hn0 : F.n x = 0 := by rw [F.n_eq x hx, hzero]; simp
        have hlap : laplacian3 F.φ x = 0 := by rw [F.gauss_law x hx, hn0, mul_zero]
        rw [laplacian3_neg, hlap, neg_zero])
      (fun x hx => by rw [F.φ_Γ₀ x hx]; norm_num)
      (fun x hx => by rw [F.φ_Γ₁ x hx]; linarith [P.hV])
      (fun x hx => by
        have hlim := tendsto_inner_grad3_of_continuousOn F.contOn_grad_φ hx (F.φ_ΓN x hx)
        have hneg : Tendsto (fun y => -(inner ℝ (grad3 F.φ y) (D.ν x))) (𝓝[D.Ω] x) (𝓝 (-0)) :=
          hlim.neg
        rw [neg_zero] at hneg
        refine hneg.congr fun y => ?_
        rw [grad3_neg, inner_neg_left])
    intro x hx
    linarith [hle x hx]
  have hφ_le : ∀ x ∈ closure D.Ω, F.φ x ≤ P.V * H.h x := by
    have hle := D.weak_max_principle (fun y => F.φ y - P.V * H.h y)
      (F.contOn_φ.sub (continuousOn_const.mul H.contOn_h))
      (F.contDiff_φ.sub (contDiffOn_const.mul H.contDiff_h))
      (fun x hx _ => by
        rw [laplacian3_sub D.isOpen_Ω F.contDiff_φ (contDiffOn_const.mul H.contDiff_h) hx,
          laplacian3_const_mul D.isOpen_Ω P.V H.contDiff_h hx, H.harmonic_h x hx, mul_zero,
          sub_zero, F.gauss_law x hx, F.n_eq x hx]
        have hratio : 0 ≤ P.e / P.ε₀ := div_nonneg P.he.le P.hε₀.le
        exact mul_nonneg hratio ENNReal.toReal_nonneg)
      (fun x hx => by rw [F.φ_Γ₀ x hx, H.h_Γ₀ x hx]; ring_nf; rfl)
      (fun x hx => by rw [F.φ_Γ₁ x hx, H.h_Γ₁ x hx]; ring_nf; rfl)
      (fun x hx => by
        have h1 := tendsto_inner_grad3_of_continuousOn F.contOn_grad_φ hx (F.φ_ΓN x hx)
        have h2 := tendsto_inner_grad3_of_continuousOn H.contOn_grad_h hx (H.h_ΓN x hx)
        have hsub : Tendsto
            (fun y => inner ℝ (grad3 F.φ y) (D.ν x) - P.V * inner ℝ (grad3 H.h y) (D.ν x))
            (𝓝[D.Ω] x) (𝓝 (0 - P.V * 0)) := h1.sub (h2.const_mul P.V)
        rw [mul_zero, sub_zero] at hsub
        refine hsub.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hdφ := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) F.contDiff_φ hy
        have hdh := differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) H.contDiff_h hy
        rw [grad3_sub F.φ (fun z => P.V * H.h z) hdφ (hdh.const_mul P.V),
          grad3_const_mul P.V H.h hdh, inner_sub_left, inner_smul_left]
        simp)
    intro x hx
    linarith [hle x hx]
  intro x hx
  exact ⟨hφ_nonneg x hx, hφ_le x hx⟩

/-! ### Lemma 1(ii): Pointwise Kinetic Current Bounds (Non-Relativistic and Relativistic) -/

/-- Lemma 1(ii) (non-relativistic): `‖J(x)‖ ≤ ε₀ √(2e/m) √(φ(x)) Δφ(x)` for every `x ∈ Ω`. -/
theorem lem_1_nonrel_J_bound (D : DiodeDomain) (P : PhysicalParams)
    (H : VacuumPotential D P.ε₀) (F : ColdKineticFlow D P) :
    ∀ x ∈ D.Ω, ‖F.J x‖ ≤ P.ε₀ * Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * laplacian3 F.φ x := by
  intro x hx
  have hφ0 : 0 ≤ F.φ x := (lem_1_nonrel_potential_bounds D P H F x (subset_closure hx)).1
  have : IsFiniteMeasure (F.f x) := F.finite_f x hx
  have hnorm : ‖F.J x‖ ≤ P.e * ∫ v, ‖v‖ ∂(F.f x) := by
    rw [F.J_eq x hx, norm_smul, Real.norm_of_nonneg P.he.le]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) P.he.le
  have hspeed : ∀ᵐ v ∂(F.f x), ‖v‖ ≤ Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) := by
    filter_upwards [F.energy_cap x hx] with v hv
    have hvsq : ‖v‖ ^ 2 ≤ (2 * P.e / P.m) * F.φ x := by
      have hm : 0 < P.m := P.hm
      have h1 : P.m * ‖v‖ ^ 2 ≤ 2 * P.e * F.φ x := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      linarith
    have hsqrt : ‖v‖ ≤ Real.sqrt ((2 * P.e / P.m) * F.φ x) := by
      calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
        _ ≤ Real.sqrt ((2 * P.e / P.m) * F.φ x) := Real.sqrt_le_sqrt hvsq
    have h2em : 0 ≤ 2 * P.e / P.m := div_nonneg (mul_nonneg zero_le_two P.he.le) P.hm.le
    rwa [Real.sqrt_mul h2em] at hsqrt
  have hint_le : ∫ v, ‖v‖ ∂(F.f x) ≤
      ∫ _v, (Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x)) ∂(F.f x) :=
    integral_mono_ae (F.int_v x hx).norm (integrable_const _) hspeed
  have hconst : ∫ _v, (Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x)) ∂(F.f x) =
      Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * F.n x := by
    rw [integral_const, smul_eq_mul, Measure.real_def, F.n_eq x hx, mul_comm]
  have hgauss : P.e * F.n x = P.ε₀ * laplacian3 F.φ x := by
    rw [F.gauss_law x hx]
    have hε₀ : P.ε₀ ≠ 0 := P.hε₀.ne'
    field_simp
  calc ‖F.J x‖
      ≤ P.e * ∫ v, ‖v‖ ∂(F.f x) := hnorm
    _ ≤ P.e * (Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * F.n x) := by
        rw [← hconst]; exact mul_le_mul_of_nonneg_left hint_le P.he.le
    _ = Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * (P.e * F.n x) := by ring
    _ = P.ε₀ * Real.sqrt (2 * P.e / P.m) * Real.sqrt (F.φ x) * laplacian3 F.φ x := by
        rw [hgauss]; ring

/-- Pure algebraic speed bound for relativistic momentum: if `(γ - 1) m c² ≤ e φ` with `φ ≥ 0`,
then `‖relVel m c p‖ ≤ c * relF (e φ / (m c²))`. -/
lemma norm_relVel_le_c_mul_relF {m c e φ : ℝ} (hm : 0 < m) (hc : 0 < c) (he : 0 < e)
    (hφ : 0 ≤ φ) (p : Point3) (hcap : (relGamma m c p - 1) * m * c ^ 2 ≤ e * φ) :
    ‖relVel m c p‖ ≤ c * relF (e * φ / (m * c ^ 2)) := by
  set ψ : ℝ := e * φ / (m * c ^ 2) with hψ_def
  have hψ : 0 ≤ ψ := by positivity
  set γ : ℝ := relGamma m c p with hγ_def
  have hmc : 0 < m * c := mul_pos hm hc
  have hγ_ge : 1 ≤ γ := by
    rw [hγ_def, relGamma]
    have hdiv0 : 0 ≤ ‖p‖ ^ 2 / (m * c) ^ 2 := by positivity
    have h1 : (1 : ℝ) ≤ 1 + ‖p‖ ^ 2 / (m * c) ^ 2 := by linarith
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (1 + ‖p‖ ^ 2 / (m * c) ^ 2) := Real.sqrt_le_sqrt h1
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ_ge
  have hγ_le : γ ≤ 1 + ψ := by
    have hmc2 : 0 < m * c ^ 2 := by positivity
    have h1 : γ - 1 ≤ ψ := by
      rw [hψ_def, le_div_iff₀ hmc2]
      linarith
    linarith
  have hγ_sq : γ ^ 2 = 1 + ‖p‖ ^ 2 / (m * c) ^ 2 := by
    rw [hγ_def, relGamma, Real.sq_sqrt (by positivity)]
  have hnorm_vel : ‖relVel m c p‖ = ‖p‖ / (m * γ) := by
    rw [relVel, norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
  have hsq_lhs : ‖relVel m c p‖ ^ 2 = c ^ 2 * (1 - 1 / γ ^ 2) := by
    rw [hnorm_vel, div_pow, mul_pow]
    have hp_sq : ‖p‖ ^ 2 = (m * c) ^ 2 * (γ ^ 2 - 1) := by
      have hmc_ne : (m * c) ^ 2 ≠ 0 := by positivity
      field_simp at hγ_sq ⊢
      linarith
    rw [hp_sq]
    have hm_ne : m ≠ 0 := hm.ne'
    have hγ_ne : γ ≠ 0 := hγ_pos.ne'
    field_simp
  have hsq_rhs : (c * relF ψ) ^ 2 = c ^ 2 * (1 - 1 / (1 + ψ) ^ 2) := by
    rw [relF, mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    have h1ψ : 1 + ψ ≠ 0 := by linarith
    field_simp
    ring
  have hsq_le : ‖relVel m c p‖ ^ 2 ≤ (c * relF ψ) ^ 2 := by
    rw [hsq_lhs, hsq_rhs]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : γ ^ 2 ≤ (1 + ψ) ^ 2 := by nlinarith
    have h2 : 1 / (1 + ψ) ^ 2 ≤ 1 / γ ^ 2 :=
      one_div_le_one_div_of_le (by positivity) h1
    linarith
  have hrhs_nonneg : 0 ≤ c * relF ψ := by
    unfold relF; positivity
  calc ‖relVel m c p‖ = Real.sqrt (‖relVel m c p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((c * relF ψ) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = c * relF ψ := Real.sqrt_sq hrhs_nonneg

/-- Lemma 1(ii) (relativistic): `‖J(x)‖ ≤ ε₀ c (m c² / e) F(ψ(x)) Δψ(x)` for every `x ∈ Ω`. -/
theorem lem_1_rel_J_bound (D : DiodeDomain) (P : PhysicalParams) (c : ℝ)
    (H : VacuumPotential D P.ε₀) (F : RelKineticFlow D P c) :
    ∀ x ∈ D.Ω,
      ‖F.J x‖ ≤
        P.ε₀ * c * (P.m * c ^ 2 / P.e) *
          relF (P.e * F.φ x / (P.m * c ^ 2)) *
          laplacian3 (fun y => P.e * F.φ y / (P.m * c ^ 2)) x := by
  intro x hx
  have hφ0 : 0 ≤ F.φ x := (lem_1_rel_potential_bounds D P c H F x (subset_closure hx)).1
  have : IsFiniteMeasure (F.f x) := F.finite_f x hx
  have hnorm : ‖F.J x‖ ≤ P.e * ∫ p, ‖relVel P.m c p‖ ∂(F.f x) := by
    rw [F.J_eq x hx, norm_smul, Real.norm_of_nonneg P.he.le]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) P.he.le
  have hspeed : ∀ᵐ p ∂(F.f x), ‖relVel P.m c p‖ ≤ c * relF (P.e * F.φ x / (P.m * c ^ 2)) := by
    filter_upwards [F.energy_cap x hx] with p hp
    exact norm_relVel_le_c_mul_relF P.hm F.hc P.he hφ0 p hp
  have hint_le : ∫ p, ‖relVel P.m c p‖ ∂(F.f x) ≤
      ∫ _p, (c * relF (P.e * F.φ x / (P.m * c ^ 2))) ∂(F.f x) :=
    integral_mono_ae (F.int_vel x hx).norm (integrable_const _) hspeed
  have hconst : ∫ _p, (c * relF (P.e * F.φ x / (P.m * c ^ 2))) ∂(F.f x) =
      c * relF (P.e * F.φ x / (P.m * c ^ 2)) * F.n x := by
    rw [integral_const, smul_eq_mul, Measure.real_def, F.n_eq x hx, mul_comm]
  have hlap_scale :
      laplacian3 (fun y => P.e * F.φ y / (P.m * c ^ 2)) x =
        (P.e / (P.m * c ^ 2)) * laplacian3 F.φ x := by
    have hfun : (fun y => P.e * F.φ y / (P.m * c ^ 2)) =
        fun y => (P.e / (P.m * c ^ 2)) * F.φ y := by
      ext y; ring
    rw [hfun, laplacian3_const_mul D.isOpen_Ω _ F.contDiff_φ hx]
  have hgauss : P.e * F.n x = P.ε₀ * laplacian3 F.φ x := by
    rw [F.gauss_law x hx]
    have hε₀ : P.ε₀ ≠ 0 := P.hε₀.ne'
    field_simp
  calc ‖F.J x‖
      ≤ P.e * ∫ p, ‖relVel P.m c p‖ ∂(F.f x) := hnorm
    _ ≤ P.e * (c * relF (P.e * F.φ x / (P.m * c ^ 2)) * F.n x) := by
        rw [← hconst]; exact mul_le_mul_of_nonneg_left hint_le P.he.le
    _ = c * relF (P.e * F.φ x / (P.m * c ^ 2)) * (P.e * F.n x) := by ring
    _ = P.ε₀ * c * (P.m * c ^ 2 / P.e) *
          relF (P.e * F.φ x / (P.m * c ^ 2)) *
          laplacian3 (fun y => P.e * F.φ y / (P.m * c ^ 2)) x := by
        rw [hgauss, hlap_scale]
        have he_ne : P.e ≠ 0 := P.he.ne'
        have hm_ne : P.m ≠ 0 := P.hm.ne'
        have hc_ne : c ≠ 0 := F.hc.ne'
        field_simp

/-! ### Lemma 1(iii): Equipotential Flux Slicing -/

/-- General equipotential flux theorem (Lemma 1(iii)): given `CoareaSlicing D H` and a
divergence-free `C¹(Ω) ∩ C⁰(cl Ω)` vector field `J` (`ContDiffOn ℝ 1 J D.Ω`,
`ContinuousOn J (closure D.Ω)`) with zero normal flux on `Γ_N` and integrable anode flux
`I = ∫_{Γ₁} J·ν dσ₁`, the equipotential flux `∫_{Σ_t} J · (∇h / ‖∇h‖) dμ_t` equals `I` for
a.e. `t ∈ (0, 1)`, hence `I ≤ ∫_{Σ_t} ‖J‖ dμ_t`. -/
theorem lem_1_equipotential_flux_general (D : DiodeDomain) {ε₀ : ℝ}
    (H : VacuumPotential D ε₀) (C : CoareaSlicing D H)
    (J : Point3 → Point3) (I : ℝ)
    (hcontDiff_J : ContDiffOn ℝ 1 J D.Ω)
    (hcontOn_J : ContinuousOn J (closure D.Ω))
    (hdiv_J : ∀ x ∈ D.Ω, div3 J x = 0)
    (hJ_ΓN : ∀ x ∈ D.ΓN, inner ℝ (J x) (D.ν x) = 0)
    (hint_J_Γ₁ : IntegrableOn (fun x => inner ℝ (J x) (D.ν x)) D.Γ₁ D.σ₁)
    (hI_eq : I = ∫ x in D.Γ₁, inner ℝ (J x) (D.ν x) ∂D.σ₁) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      I = ∫ x, inner ℝ (J x) ((1 / ‖grad3 H.h x‖) • grad3 H.h x) ∂(C.muSlice t) ∧
      I ≤ ∫ x, ‖J x‖ ∂(C.muSlice t) := by
  let Φ : ℝ → ℝ := fun t =>
    ∫ x, inner ℝ (J x) ((1 / ‖grad3 H.h x‖) • grad3 H.h x) ∂(C.muSlice t)
  have hInt_normJ_gradh :
      IntegrableOn (fun x => ‖J x‖ * ‖grad3 H.h x‖) D.Ω volume := by
    have hcont : ContinuousOn (fun x => ‖J x‖ * ‖grad3 H.h x‖) (closure D.Ω) :=
      hcontOn_J.norm.mul H.contOn_grad_h.norm
    exact (hcont.integrableOn_compact D.isCompact_closure_Ω).mono_set subset_closure
  have hInt_unit_gradh :
      IntegrableOn
        (fun x => inner ℝ (J x) ((1 / ‖grad3 H.h x‖) • grad3 H.h x) * ‖grad3 H.h x‖)
        D.Ω volume := by
    have hcont : ContinuousOn (fun x => inner ℝ (J x) (grad3 H.h x)) (closure D.Ω) :=
      hcontOn_J.inner H.contOn_grad_h
    have hint0 : IntegrableOn (fun x => inner ℝ (J x) (grad3 H.h x)) D.Ω volume :=
      (hcont.integrableOn_compact D.isCompact_closure_Ω).mono_set subset_closure
    refine hint0.congr_fun_ae ?_
    filter_upwards [C.ae_grad_h_ne_zero] with x hx
    rw [inner_smul_right]
    have hpos : ‖grad3 H.h x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    field_simp
  have hΦ_int : IntervalIntegrable Φ volume 0 1 :=
    (C.coarea_integrable_slice _ hInt_unit_gradh).2
  have hJ_slice_int :
      ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        Integrable (fun x => ‖J x‖) (C.muSlice t) :=
    (C.coarea_integrable_slice (fun x => ‖J x‖) hInt_normJ_gradh).1
  have hunit_slice_int :
      ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        Integrable (fun x => inner ℝ (J x) ((1 / ‖grad3 H.h x‖) • grad3 H.h x)) (C.muSlice t) :=
    (C.coarea_integrable_slice _ hInt_unit_gradh).1
  have hloc : LocallyIntegrableOn (fun t => Φ t - I) (Set.Ioo (0 : ℝ) 1) volume := by
    have hint_Ioc : IntegrableOn (fun t => Φ t - I) (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (hΦ_int.sub intervalIntegrable_const)
    exact (hint_Ioc.mono_set Set.Ioo_subset_Ioc_self).locallyIntegrableOn
  have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by
    rw [ae_iff]
    have : {t : ℝ | ¬t ≠ 1} = {(1 : ℝ)} := by ext t; simp
    rw [this]; exact measure_singleton 1
  have htest :
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Set.Ioo (0 : ℝ) 1 →
        ∫ t, g t • (Φ t - I) = 0 := by
    intro g hg_smooth hg_supp hg_sub
    let χ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s
    have hχ_deriv : ∀ t : ℝ, HasDerivAt χ (g t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right
        (hg_smooth.continuous.intervalIntegrable 0 t)
        (hg_smooth.continuous.stronglyMeasurableAtFilter _ _)
        hg_smooth.continuous.continuousAt
    have hχ_contDiff : ContDiff ℝ 1 χ := by
      refine contDiff_one_iff_deriv.mpr ⟨fun t => (hχ_deriv t).differentiableAt, ?_⟩
      have hderiv_eq : deriv χ = g := funext fun t => (hχ_deriv t).deriv
      rw [hderiv_eq]
      exact hg_smooth.continuous
    have hχ_0 : χ 0 = 0 := intervalIntegral.integral_same
    have hχ_1 : χ 1 = ∫ s in (0 : ℝ)..1, g s := rfl
    let Fχ : Point3 → Point3 := fun x => χ (H.h x) • J x
    have hFχ_contDiff : ContDiffOn ℝ 1 Fχ D.Ω :=
      (hχ_contDiff.comp_contDiffOn (H.contDiff_h.of_le (by norm_num))).smul hcontDiff_J
    have hFχ_contOn : ContinuousOn Fχ (closure D.Ω) :=
      (hχ_contDiff.continuous.comp_continuousOn H.contOn_h).smul hcontOn_J
    have hdiv_Fχ : ∀ x ∈ D.Ω, div3 Fχ x = g (H.h x) * inner ℝ (J x) (grad3 H.h x) := by
      intro x hx
      have hdh : DifferentiableAt ℝ H.h x :=
        differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) H.contDiff_h hx
      have hdJ : DifferentiableAt ℝ J x :=
        differentiableAt_of_contDiffOn D.isOpen_Ω (by decide) hcontDiff_J hx
      have hdχh : DifferentiableAt ℝ (fun y => χ (H.h y)) x :=
        ((hχ_deriv (H.h x)).differentiableAt).comp x hdh
      rw [div3_smul hdχh hdJ, hdiv_J x hx, mul_zero, add_zero,
        grad3_comp_real (hχ_deriv (H.h x)) hdh, inner_smul_left, real_inner_comm]
      simp
    have hInt_div : IntegrableOn (div3 Fχ) D.Ω volume := by
      have hcont : ContinuousOn (fun x => g (H.h x) * inner ℝ (J x) (grad3 H.h x)) (closure D.Ω) :=
        (hg_smooth.continuous.comp_continuousOn H.contOn_h).mul (hcontOn_J.inner H.contOn_grad_h)
      exact ((hcont.integrableOn_compact D.isCompact_closure_Ω).mono_set subset_closure).congr_fun
        (fun x hx => (hdiv_Fχ x hx).symm) D.isOpen_Ω.measurableSet
    have hΓ₀_zero : ∀ x ∈ D.Γ₀, inner ℝ (Fχ x) (D.ν x) = 0 := by
      intro x hx
      simp [Fχ, H.h_Γ₀ x hx, hχ_0]
    have hΓN_zero : ∀ x ∈ D.ΓN, inner ℝ (Fχ x) (D.ν x) = 0 := by
      intro x hx
      simp [Fχ, inner_smul_left, hJ_ΓN x hx]
    have hΓ₁_eq : ∀ x ∈ D.Γ₁, inner ℝ (Fχ x) (D.ν x) = χ 1 * inner ℝ (J x) (D.ν x) := by
      intro x hx
      simp [Fχ, H.h_Γ₁ x hx, inner_smul_left]
    have hInt_Γ₁ : IntegrableOn (fun x => inner ℝ (Fχ x) (D.ν x)) D.Γ₁ D.σ₁ :=
      IntegrableOn.congr_fun (hint_J_Γ₁.const_mul (χ 1)) (fun x hx => (hΓ₁_eq x hx).symm)
        D.measurableSet_Γ₁
    have hgreen := D.gauss_green Fχ hFχ_contDiff hFχ_contOn hInt_div
      (IntegrableOn.congr_fun (integrableOn_zero (μ := D.σ₀) (s := D.Γ₀))
        (fun x hx => (hΓ₀_zero x hx).symm) D.measurableSet_Γ₀)
      hInt_Γ₁
      (IntegrableOn.congr_fun (integrableOn_zero (μ := D.σN) (s := D.ΓN))
        (fun x hx => (hΓN_zero x hx).symm) D.measurableSet_ΓN)
    have hgreen_rhs : ∫ x in D.Ω, div3 Fχ x = (∫ s in (0 : ℝ)..1, g s) * I := by
      rw [hgreen]
      have h0 : ∫ x in D.Γ₀, inner ℝ (Fχ x) (D.ν x) ∂D.σ₀ = 0 := by
        rw [setIntegral_congr_fun D.measurableSet_Γ₀ hΓ₀_zero]; simp
      have hN : ∫ x in D.ΓN, inner ℝ (Fχ x) (D.ν x) ∂D.σN = 0 := by
        rw [setIntegral_congr_fun D.measurableSet_ΓN hΓN_zero]; simp
      have h1 : ∫ x in D.Γ₁, inner ℝ (Fχ x) (D.ν x) ∂D.σ₁ = χ 1 * I := by
        rw [setIntegral_congr_fun D.measurableSet_Γ₁ hΓ₁_eq, integral_const_mul, hI_eq]
      rw [h0, h1, hN, zero_add, add_zero, hχ_1]
    have hcoarea_int :
        IntegrableOn
          (fun x =>
            (g (H.h x) * inner ℝ (J x) ((1 / ‖grad3 H.h x‖) • grad3 H.h x)) * ‖grad3 H.h x‖)
          D.Ω volume := by
      refine hInt_div.congr_fun_ae ?_
      filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet, C.ae_grad_h_ne_zero] with x hx hne
      rw [hdiv_Fχ x hx, inner_smul_right]
      have hpos : ‖grad3 H.h x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      field_simp
    have hcoarea := C.coarea_eq
      (fun x => g (H.h x) * inner ℝ (J x) ((1 / ‖grad3 H.h x‖) • grad3 H.h x)) hcoarea_int
    have hlhs_eq : ∫ x in D.Ω, div3 Fχ x = ∫ t in (0 : ℝ)..1, g t * Φ t := by
      have h1 : ∫ x in D.Ω, div3 Fχ x =
          ∫ x in D.Ω,
            (g (H.h x) * inner ℝ (J x) ((1 / ‖grad3 H.h x‖) • grad3 H.h x)) * ‖grad3 H.h x‖ := by
        refine setIntegral_congr_ae D.isOpen_Ω.measurableSet ?_
        have hne' : ∀ᵐ x ∂volume, x ∈ D.Ω → grad3 H.h x ≠ 0 :=
          (ae_restrict_iff' D.isOpen_Ω.measurableSet).mp C.ae_grad_h_ne_zero
        filter_upwards [hne'] with x hne hx
        rw [hdiv_Fχ x hx, inner_smul_right]
        have hpos : ‖grad3 H.h x‖ ≠ 0 := norm_ne_zero_iff.mpr (hne hx)
        field_simp
      rw [h1, hcoarea]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne1] with t htn1 ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht1 : t < 1 := lt_of_le_of_ne ht.2 htn1
      have hslice : ∫ x, g (H.h x) * inner ℝ (J x) ((1 / ‖grad3 H.h x‖) • grad3 H.h x)
          ∂(C.muSlice t) =
          ∫ x, g t * inner ℝ (J x) ((1 / ‖grad3 H.h x‖) • grad3 H.h x) ∂(C.muSlice t) := by
        refine integral_congr_ae ?_
        filter_upwards [C.supported_slice t ⟨ht.1, ht1⟩] with x hx
        rw [hx.2]
      rw [hslice, integral_const_mul]
    have hdiff_zero : ∫ t in (0 : ℝ)..1, g t * (Φ t - I) = 0 := by
      have hgΦ : IntervalIntegrable (fun t => g t * Φ t) volume 0 1 := by
        have h1 := (C.coarea_integrable_slice
          (fun x => g (H.h x) * inner ℝ (J x) ((1 / ‖grad3 H.h x‖) • grad3 H.h x)) hcoarea_int).2
        refine h1.congr_ae ?_
        filter_upwards [ae_restrict_of_ae hne1, ae_restrict_mem measurableSet_uIoc] with t htn1 ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        have ht1 : t < 1 := lt_of_le_of_ne ht.2 htn1
        have hslice : ∫ x, g (H.h x) * inner ℝ (J x) ((1 / ‖grad3 H.h x‖) • grad3 H.h x)
            ∂(C.muSlice t) =
            ∫ x, g t * inner ℝ (J x) ((1 / ‖grad3 H.h x‖) • grad3 H.h x) ∂(C.muSlice t) := by
          refine integral_congr_ae ?_
          filter_upwards [C.supported_slice t ⟨ht.1, ht1⟩] with x hx
          rw [hx.2]
        rw [hslice, integral_const_mul]
      have hgI : IntervalIntegrable (fun t => g t * I) volume 0 1 :=
        (hg_smooth.continuous.mul continuous_const).intervalIntegrable 0 1
      have hsub_fn : (fun t => g t * (Φ t - I)) = fun t => g t * Φ t - g t * I := by
        ext t; ring
      rw [hsub_fn, intervalIntegral.integral_sub hgΦ hgI, intervalIntegral.integral_mul_const,
        ← hlhs_eq, hgreen_rhs, sub_self]
    have hfull_eq : ∫ t, g t • (Φ t - I) = ∫ t in (0 : ℝ)..1, g t * (Φ t - I) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      have hsupp : Function.support (fun t => g t • (Φ t - I)) ⊆ Set.Ioc 0 1 := by
        intro t ht
        have hg_ne : g t ≠ 0 := by
          intro h0; exact ht (by simp [h0])
        exact Set.Ioo_subset_Ioc_self (hg_sub (subset_tsupport g hg_ne))
      have h1 : ∫ t in Set.Ioc (0 : ℝ) 1, g t • (Φ t - I) = ∫ t, g t • (Φ t - I) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
          by_contra hne
          exact ht (hsupp hne)
      rw [← h1]
      simp only [smul_eq_mul]
    rw [hfull_eq, hdiff_zero]
  have hae_eq : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), Φ t = I := by
    have h0 :=
      (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
        hloc htest
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h0] with t ht htmem
    linarith [ht htmem]
  filter_upwards [hae_eq, hunit_slice_int, hJ_slice_int, C.ae_grad_h_ne_zero_slice]
    with t ht_eq hunit_int hJ_int hgrad_ne
  refine ⟨ht_eq.symm, ?_⟩
  rw [← ht_eq]
  refine integral_mono_ae hunit_int hJ_int ?_
  filter_upwards [hgrad_ne] with x hx
  have hnorm_unit : ‖(1 / ‖grad3 H.h x‖) • grad3 H.h x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  calc inner ℝ (J x) ((1 / ‖grad3 H.h x‖) • grad3 H.h x)
      ≤ ‖J x‖ * ‖(1 / ‖grad3 H.h x‖) • grad3 H.h x‖ := real_inner_le_norm _ _
    _ = ‖J x‖ := by rw [hnorm_unit, mul_one]

/-- Lemma 1(iii) for `ColdKineticFlow`. -/
theorem lem_1_nonrel_equipotential_flux (D : DiodeDomain) (P : PhysicalParams)
    (H : VacuumPotential D P.ε₀) (C : CoareaSlicing D H) (F : ColdKineticFlow D P) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      F.I = ∫ x, inner ℝ (F.J x) ((1 / ‖grad3 H.h x‖) • grad3 H.h x) ∂(C.muSlice t) ∧
      F.I ≤ ∫ x, ‖F.J x‖ ∂(C.muSlice t) :=
  lem_1_equipotential_flux_general D H C F.J F.I F.contDiff_J F.contOn_J F.div_J F.J_ΓN
    F.int_J_Γ₁ F.I_eq

/-- Lemma 1(iii) for `RelKineticFlow`. -/
theorem lem_1_rel_equipotential_flux (D : DiodeDomain) (P : PhysicalParams) (c : ℝ)
    (H : VacuumPotential D P.ε₀) (C : CoareaSlicing D H) (F : RelKineticFlow D P c) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      F.I = ∫ x, inner ℝ (F.J x) ((1 / ‖grad3 H.h x‖) • grad3 H.h x) ∂(C.muSlice t) ∧
      F.I ≤ ∫ x, ‖F.J x‖ ∂(C.muSlice t) :=
  lem_1_equipotential_flux_general D H C F.J F.I F.contDiff_J F.contOn_J F.div_J F.J_ΓN
    F.int_J_Γ₁ F.I_eq

end SpaceChargeLaw
