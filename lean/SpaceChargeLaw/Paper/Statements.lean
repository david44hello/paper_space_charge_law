-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpaceChargeLaw.Defs.Basic

import SpaceChargeLaw.Proofs.HullJaffe

/-!
# Paper Statements — The Child–Langmuir Law Caps Steady Cold Unipolar 3D Parallel-Plate Current in Any Static Magnetic Field

Theorem numbers match version 1 of the paper (`space_charge_law_v1.tex`, `space_charge_law_v1.pdf`).
Every docstring above a compared theorem names all hypotheses of its Lean statement.
-/

@[expose] public section

namespace SpaceChargeLaw.Paper

open MeasureTheory Filter Topology BigOperators

/-- **Proposition 1(2) (Master 3D Weighted Sturm–Picone / Hardy–Child–Langmuir Identity).**
On a bounded connected diode domain `D` (`DiodeDomain`, carrying the textbook Gauss–Green
divergence theorem and weak maximum principle), for `V > 0`, a Sturm–Picone test family `S`
(`SturmPiconeFamily D` with nonnegative `W`, positive `η`, smooth approximations `(Wε, ηε)`
obeying `sturmPiconeOp (ηε ε) (Wε ε) ≤ 0`, `Wε ε = 0` on `Γ₁`, `∂_n Wε ≥ 0` on `Γ₀`,
`∂_n Wε ≤ 0` on `Γ₁`, homogeneous Neumann conditions on `Γ_N`, and anode flux limit
`S.anodeFlux`), and any potential `φ ∈ C⁰(closure Ω) ∩ C²(Ω)` with `grad3 φ` continuous on
`closure Ω`, `φ ≥ 0` on `closure Ω`, `Δφ ≥ 0` in `Ω`, `φ = 0` on `Γ₀`, `φ ≤ V` on `Γ₁`,
`∂_n φ = 0` on `Γ_N`, `∂_n φ ≤ 0` on `Γ₀`, and integrable `∂_n φ` on `Γ₀`, `Δφ` on `Ω`,
and `‖∇φ‖²` on `Ω`: both bulk integrals are integrable on `Ω` and satisfy
`(3/2) ∫_Ω W √φ Δφ + (4/3) ∫_Ω W η² ‖∇(φ^(3/4)/η)‖² ≤ S.anodeFlux * V^(3/2)`. -/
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
    (hgrad_φ_Γ₀ : ∀ x ∈ D.Γ₀, inner ℝ (grad3 φ x) (D.ν x) ≤ 0)
    (hint_grad_φ_Γ₀ : IntegrableOn (fun x => inner ℝ (grad3 φ x) (D.ν x)) D.Γ₀ D.σ₀)
    (hint_lap_φ : IntegrableOn (laplacian3 φ) D.Ω volume)
    (hint_grad_sq_φ : IntegrableOn (fun x => ‖grad3 φ x‖ ^ 2) D.Ω volume) :
    IntegrableOn (fun x => S.W x * Real.sqrt (φ x) * laplacian3 φ x) D.Ω volume ∧
    IntegrableOn (fun x => S.W x * (S.η x) ^ 2 *
      ‖grad3 (fun y => (φ y) ^ ((3 : ℝ) / 4) / S.η y) x‖ ^ 2) D.Ω volume ∧
    (3 / 2 : ℝ) * (∫ x in D.Ω, S.W x * Real.sqrt (φ x) * laplacian3 φ x) +
      (4 / 3 : ℝ) * (∫ x in D.Ω, S.W x * (S.η x) ^ 2 *
        ‖grad3 (fun y => (φ y) ^ ((3 : ℝ) / 4) / S.η y) x‖ ^ 2) ≤
      S.anodeFlux * V ^ ((3 : ℝ) / 2) :=
  SpaceChargeLaw.prop_1_master_weighted D hV S hcontOn_φ hcontDiff_φ hcontOn_grad_φ
    hφ_nonneg hlap_nonneg hφ_Γ₀ hφ_Γ₁_le hφ_ΓN hgrad_φ_Γ₀ hint_grad_φ_Γ₀ hint_lap_φ hint_grad_sq_φ

/-- **Proposition 1(1) (Master 3D Power-Law Sturm–Picone Identity, `p ∈ [0, 1)`).**
On a bounded connected diode domain `D` with `ε₀ > 0`, `V > 0`, vacuum harmonic potential `H`
(`VacuumPotential D ε₀`), potential `φ` satisfying the same regularity, sign, boundary, and
integrability hypotheses as Proposition 1(2), and any exponent `p ∈ [0, 1)`: the weight `wp p`
integrates to `(p + 1) / (2 (1 - p))` on `[0, 1]`, the bulk source term is integrable on `Ω`
(and the Hardy gradient term is integrable for `p > 0`), and
`(p + 1) ∫_Ω wp(p, h) φ^p Δφ + (4p/(p+1)) ∫_Ω wp(p, h) h² ‖∇(φ^((p+1)/2)/h)‖² ≤ V^(p+1) (C_vac/ε₀)`. -/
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
    (hgrad_φ_Γ₀ : ∀ x ∈ D.Γ₀, inner ℝ (grad3 φ x) (D.ν x) ≤ 0)
    (hint_grad_φ_Γ₀ : IntegrableOn (fun x => inner ℝ (grad3 φ x) (D.ν x)) D.Γ₀ D.σ₀)
    (hint_lap_φ : IntegrableOn (laplacian3 φ) D.Ω volume)
    (hint_grad_sq_φ : IntegrableOn (fun x => ‖grad3 φ x‖ ^ 2) D.Ω volume)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (∫ t in (0 : ℝ)..1, wp p t) = (p + 1) / (2 * (1 - p)) ∧
    IntegrableOn (fun x => wp p (H.h x) * (φ x) ^ p * laplacian3 φ x) D.Ω volume ∧
    (0 < p → IntegrableOn (fun x => wp p (H.h x) * (H.h x) ^ 2 *
      ‖grad3 (fun y => (φ y) ^ ((p + 1) / 2) / H.h y) x‖ ^ 2) D.Ω volume) ∧
    (p + 1) * (∫ x in D.Ω, wp p (H.h x) * (φ x) ^ p * laplacian3 φ x) +
      (4 * p / (p + 1)) * (∫ x in D.Ω, wp p (H.h x) * (H.h x) ^ 2 *
        ‖grad3 (fun y => (φ y) ^ ((p + 1) / 2) / H.h y) x‖ ^ 2) ≤
      V ^ (p + 1) * (H.Cvac / ε₀) :=
  SpaceChargeLaw.prop_1_master_power_law D hε₀ hV H hcontOn_φ hcontDiff_φ hcontOn_grad_φ
    hφ_nonneg hlap_nonneg hφ_Γ₀ hφ_Γ₁_le hφ_ΓN hgrad_φ_Γ₀ hint_grad_φ_Γ₀ hint_lap_φ hint_grad_sq_φ
    hp0 hp1

/-- **Theorem 1 (Exact 3D Planar Child–Langmuir Law, Deficit Inequality, and Full Rigidity).**
For any bounded connected diode domain `D`, positive physical parameters `P`, vacuum harmonic
potential `H`, planar geometry `G` (`h(x) = x₂ / d`, `C_vac = ε₀ A / d`), Federer coarea
slicing `C`, and steady cold non-relativistic kinetic flow `F` obeying (H1)–(H3) (allowing any
static magnetic field):
(1) the exact 3D deficit inequality holds;
(2) unconditionally `F.I ≤ I_CL P.ε₀ P.e P.m P.V G.d G.A`;
(3) when `D.Γ₁` is nonempty and `F.I = I_CL`, rigidity holds: `φ(x) = V (x₂ / d)^(4/3)`
everywhere in `D.Ω`, `J = J_CL e₃` a.e. in `D.Ω`, and `f(x, ·)` is supported on the ballistic
velocity `√(2eφ(x)/m) e₃` for a.e. `x ∈ D.Ω`. -/
theorem thm_1_planar_child_langmuir (D : DiodeDomain) (P : PhysicalParams)
    (H : VacuumPotential D P.ε₀) (G : PlanarGeometry D H) (C : CoareaSlicing D H)
    (F : ColdKineticFlow D P) :
    (F.I + (16 / 9 : ℝ) * P.ε₀ * Real.sqrt (2 * P.e / P.m) * G.d ^ (-(2 : ℝ) / 3) *
      (∫ x in D.Ω, ((x 2) ^ (-(1 : ℝ) / 3) - G.d ^ (-(1 : ℝ) / 3)) * (x 2) ^ 2 *
        ‖grad3 (fun y => (F.φ y) ^ ((3 : ℝ) / 4) / y 2) x‖ ^ 2) ≤
      I_CL P.ε₀ P.e P.m P.V G.d G.A) ∧
    F.I ≤ I_CL P.ε₀ P.e P.m P.V G.d G.A ∧
    (D.Γ₁.Nonempty → F.I = I_CL P.ε₀ P.e P.m P.V G.d G.A →
      (∀ x ∈ D.Ω, F.φ x = P.V * (x 2 / G.d) ^ ((4 : ℝ) / 3)) ∧
      (∀ᵐ x ∂(volume.restrict D.Ω), F.J x = J_CL P.ε₀ P.e P.m P.V G.d • e3 2) ∧
      (∀ᵐ x ∂(volume.restrict D.Ω), ∀ᵐ v ∂(F.f x),
        v = Real.sqrt (2 * P.e * F.φ x / P.m) • e3 2)) :=
  SpaceChargeLaw.thm_1_planar_child_langmuir D P H G C F

/-- **Theorem 2(a) (Arbitrary-3D Coarea Law).**
For any bounded connected diode domain `D`, positive parameters `P`, vacuum harmonic potential
`H`, Federer coarea slicing `C`, cold kinetic flow `F`, and positive upper envelope `M(t)` on
`(0, 1)` bounding `‖∇h‖ ≤ M(t)` a.e. on `Σ_t`, bounded above on some compact subinterval
`[t₁, t₂] ⊂ (0, 1)` with `(t^(-1/3) - 1) / M(t)` integrable on `[0, 1]`:
the denominator integral is strictly positive and
`F.I ≤ (2/9) √(2e/m) C_vac V^(3/2) / ∫_0^1 (t^(-1/3) - 1) / M(t) dt`. -/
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
      (H.Cvac * P.V ^ ((3 : ℝ) / 2) / ∫ t in (0 : ℝ)..1, (t ^ (-(1 : ℝ) / 3) - 1) / M t) :=
  SpaceChargeLaw.thm_2a_curved_coarea D P H C F M hM_pos hM_bound hM_bdd hInt_den

/-- **Theorem 4(a) (Arbitrary-3D Relativistic Space-Charge Law with Self-Magnetic Fields).**
For any bounded connected diode domain `D`, positive parameters `P`, speed of light `c`,
vacuum harmonic potential `H`, Federer coarea slicing `C`, steady cold relativistic kinetic
flow `F` (`RelKineticFlow D P c`), positive upper envelope `M(t)` bounding `‖∇h‖ ≤ M(t)` a.e.
on `Σ_t`, and exponent `p ∈ [0, 1/2]` with `wp p t / M t` integrable and positively integrated
on `[0, 1]`:
`F.I ≤ ε₀ c (m c² / e) (C_vac / ε₀) (relCp p ψV * ψV^(p+1)) / ((p+1) ∫_0^1 wp p t / M t dt)`. -/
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
      (relCp p ψV * ψV ^ (p + 1) / ((p + 1) * ∫ t in (0 : ℝ)..1, wp p t / M t)) :=
  SpaceChargeLaw.thm_4a_relativistic_curved D P c H C F M hM_pos hM_bound hp0 hp1 hInt_wpM hden_pos

/-- **Theorem 4(b) (Exact 3D Planar Relativistic Space-Charge Law, `I_CL` Limit, and Jory–Trivelpiece Limit).**
For any bounded connected diode domain `D`, positive parameters `P`, speed of light `c`,
vacuum harmonic potential `H`, planar geometry `G`, Federer coarea slicing `C`, and steady cold
relativistic kinetic flow `F`:
(1) for every `p ∈ [0, 1/2]`, the closed-form 3D planar relativistic ceiling holds;
(2) at `p = 1/2`, `F.I ≤ I_CL P.ε₀ P.e P.m P.V G.d G.A`;
(3) at `p = 0`, `F.I ≤ 2 ε₀ c F(ψV) V A / d² < 2 ε₀ c V A / d²`. -/
theorem thm_4b_relativistic_planar (D : DiodeDomain) (P : PhysicalParams) (c : ℝ)
    (H : VacuumPotential D P.ε₀) (G : PlanarGeometry D H) (C : CoareaSlicing D H)
    (F : RelKineticFlow D P c) :
    let ψV : ℝ := P.e * P.V / (P.m * c ^ 2)
    (∀ p ∈ Set.Icc (0 : ℝ) (1 / 2),
      F.I ≤ P.ε₀ * c * (P.m * c ^ 2 / P.e) * (G.A / G.d ^ 2) *
        (2 * (1 - p) / (p + 1) ^ 2 * relCp p ψV * ψV ^ (p + 1))) ∧
    F.I ≤ I_CL P.ε₀ P.e P.m P.V G.d G.A ∧
    F.I ≤ 2 * P.ε₀ * c * relF ψV * P.V * G.A / G.d ^ 2 ∧
    F.I < 2 * P.ε₀ * c * P.V * G.A / G.d ^ 2 :=
  SpaceChargeLaw.thm_4b_relativistic_planar D P c H G C F

/-- **Theorem 5(b)(ii) (Optimized Two-Sided 3D Planar Bursian–Jaffé Injected-Beam Ceiling).**
For any bounded connected diode domain `D`, positive `ε₀, e, m, V₀` and `V ≥ 0`, vacuum harmonic
potential `H`, planar geometry `G`, coarea slicing `C`, injected-beam kinetic flow `F`
(allowing arbitrary 3D virtual cathodes `φ < 0`), split-cylinder Gauss–Green structure `SP` at
height `zStar ∈ (0, d)` with measurable finite-measure split plane `SP.midPlane`, and positive
shifts `rL, rR > 0` satisfying `fB rL / (zStar / d) + fB rR / (1 - zStar / d) ≤ 0`:
the two-sided Bursian–Jaffé ceiling holds. -/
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
        ((3 / 2 : ℝ) * (fI rL * (zStar / G.d) + fI rR * (1 - zStar / G.d)))) :=
  SpaceChargeLaw.thm_5b_optimized_family D H G C F SP hmid_meas hmid_fin hrL hrR hmatch

/-- **Theorem 5(b)(i) (Universal Closed-Form 3D Planar Bursian–Jaffé Ceiling and Grounded Drift Ceiling).**
Under the hypotheses of Theorem 5(b)(ii) assuming a split-cylinder Gauss–Green structure at the
balanced split height `zStar = d V₀^(3/4) / (V₀^(3/4) + (V + V₀)^(3/4))` with measurable
finite-measure split plane:
`F.I ≤ (1369/1440) ε₀ √(2e/m) (A/d²) (V₀^(3/4) + (V + V₀)^(3/4))²`, and for grounded plates
(`V = 0`), `F.I ≤ (1369/160) I_CL ε₀ e m V₀ G.d G.A`. -/
theorem thm_5b_universal_ceiling (D : DiodeDomain) {ε₀ e m V V₀ : ℝ}
    (H : VacuumPotential D ε₀) (G : PlanarGeometry D H) (C : CoareaSlicing D H)
    (F : InjectedKineticFlow D ε₀ e m V V₀)
    (hSplit :
      let zStar : ℝ := G.d * (V₀ ^ ((3 : ℝ) / 4) / (V₀ ^ ((3 : ℝ) / 4) + (V + V₀) ^ ((3 : ℝ) / 4)))
      ∃ SP : SplitPlanarGreen D H G zStar,
        MeasurableSet SP.midPlane ∧ SP.σmid SP.midPlane < ⊤) :
    F.I ≤ (1369 / 1440 : ℝ) * ε₀ * Real.sqrt (2 * e / m) * (G.A / G.d ^ 2) *
      (V₀ ^ ((3 : ℝ) / 4) + (V + V₀) ^ ((3 : ℝ) / 4)) ^ 2 ∧
    (V = 0 → F.I ≤ (1369 / 160 : ℝ) * I_CL ε₀ e m V₀ G.d G.A) :=
  SpaceChargeLaw.thm_5b_universal_ceiling D H G C F hSplit

end SpaceChargeLaw.Paper
