-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Core definitions for 3D Steady Space-Charge-Limited Current (SCLC)

All definitions used in the compared theorems of the paper stand in this single module,
in the exact order mirrored in `RegistryChallenge.lean`.
-/

@[expose] public section

namespace SpaceChargeLaw

open MeasureTheory Filter Topology

/-! ### 1. Ambient Euclidean spaces and differential operators -/

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev Point3 := EuclideanSpace ℝ (Fin 3)

/-- Two-dimensional Euclidean space `ℝ²`. -/
abbrev Point2 := EuclideanSpace ℝ (Fin 2)

/-- Standard basis vector `e_i` in `ℝ³`. -/
noncomputable def e3 (i : Fin 3) : Point3 :=
  EuclideanSpace.single i (1 : ℝ)

/-- Partial derivative `∂_i f(x)` along the `i`-th coordinate axis in `ℝ³`. -/
noncomputable def partial3 (i : Fin 3) (f : Point3 → ℝ) (x : Point3) : ℝ :=
  fderiv ℝ f x (e3 i)

/-- Euclidean gradient `∇f(x) ∈ ℝ³`. -/
noncomputable def grad3 (f : Point3 → ℝ) (x : Point3) : Point3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i => partial3 i f x)

/-- Euclidean Laplacian `Δf(x) = ∑_i ∂_i² f(x)` in `ℝ³`. -/
noncomputable def laplacian3 (f : Point3 → ℝ) (x : Point3) : ℝ :=
  ∑ i : Fin 3, partial3 i (partial3 i f) x

/-- Euclidean divergence `∇·F(x) = ∑_i ∂_i F_i(x)` in `ℝ³`. -/
noncomputable def div3 (F : Point3 → Point3) (x : Point3) : ℝ :=
  ∑ i : Fin 3, partial3 i (fun y => F y i) x

/-! ### 2. Classical and analytical space-charge formulas -/

/-- Classical 1D planar Child–Langmuir current density `J_CL = (4/9) ε₀ √(2e/m) V^(3/2) / d²`. -/
noncomputable def J_CL (ε₀ e m V d : ℝ) : ℝ :=
  (4 / 9 : ℝ) * ε₀ * Real.sqrt (2 * e / m) * (V ^ ((3 : ℝ) / 2) / d ^ 2)

/-- Classical 1D planar Child–Langmuir total current `I_CL = J_CL * A`. -/
noncomputable def I_CL (ε₀ e m V d A : ℝ) : ℝ :=
  J_CL ε₀ e m V d * A

/-- Power-law Sturm–Picone weight `w_p(t)` for `p ∈ [0, 1)` (`α = (3p - 1)/(p + 1)`). -/
noncomputable def wp (p t : ℝ) : ℝ :=
  if p = 1 / 3 then -Real.log t
  else (t ^ (-((3 * p - 1) / (p + 1))) - 1) / ((3 * p - 1) / (p + 1))

/-- Regularized Sturm–Picone weight `w_{p,ε}(t)` for `p ∈ [0, 1)` and `ε > 0`. -/
noncomputable def wpEps (p ε t : ℝ) : ℝ :=
  if p = 1 / 3 then Real.log ((1 + ε) / (t + ε))
  else
    ((t + ε) ^ (-((3 * p - 1) / (p + 1))) - (1 + ε) ^ (-((3 * p - 1) / (p + 1)))) /
      ((3 * p - 1) / (p + 1))

/-- Relativistic Lorentz factor `γ(p) = √(1 + ‖p‖² / (m c)²)`. -/
noncomputable def relGamma (m c : ℝ) (p : Point3) : ℝ :=
  Real.sqrt (1 + ‖p‖ ^ 2 / (m * c) ^ 2)

/-- Relativistic velocity `v(p) = p / (m γ(p))`. -/
noncomputable def relVel (m c : ℝ) (p : Point3) : Point3 :=
  (1 / (m * relGamma m c p)) • p

/-- Relativistic speed-to-light ratio `F(ψ) = √(ψ (2 + ψ)) / (1 + ψ)`. -/
noncomputable def relF (ψ : ℝ) : ℝ :=
  Real.sqrt (ψ * (2 + ψ)) / (1 + ψ)

/-- Optimal point `ψ_*(p, ψ_V) = min((-3 + √(1 + 4/p))/2, ψ_V)` for `p ∈ (0, 1/2)`. -/
noncomputable def relPsiStar (p ψV : ℝ) : ℝ :=
  min ((-3 + Real.sqrt (1 + 4 / p)) / 2) ψV

/-- Closed-form envelope constant `c_p(ψ_V) = sup_{ψ ∈ (0, ψ_V]} F(ψ) / ψ^p`. -/
noncomputable def relCp (p ψV : ℝ) : ℝ :=
  if p = 0 then relF ψV
  else if p = 1 / 2 then Real.sqrt 2
  else relF (relPsiStar p ψV) / (relPsiStar p ψV) ^ p

/-- Hull cutoff magnetic field `B_H = (1/d) √(2 m V / e)`. -/
noncomputable def hullB (e m V d : ℝ) : ℝ :=
  (1 / d) * Real.sqrt (2 * m * V / e)

/-- Crossed-field magnetically insulated ceiling `M(b) = (1/2) / ∫_0^1 (s^(-1/3) - 1) / √(1 - b² s) ds`. -/
noncomputable def hullCeiling (b : ℝ) : ℝ :=
  (1 / 2 : ℝ) / ∫ s in (0 : ℝ)..1, (s ^ (-(1 : ℝ) / 3) - 1) / Real.sqrt (1 - b ^ 2 * s)

/-- Auxiliary boundary-interface function `f_B(r)` in the two-sided Bursian–Jaffé weight. -/
noncomputable def fB (r : ℝ) : ℝ :=
  (r ^ (-(4 : ℝ) / 3) - (4 / 3 : ℝ) * r⁻¹ * (1 + r) ^ (-(1 : ℝ) / 3)) /
    (r ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3))

/-- Auxiliary electrode-flux function `f_E(r)` in the two-sided Bursian–Jaffé weight. -/
noncomputable def fE (r : ℝ) : ℝ :=
  ((1 / 3 : ℝ) * (1 + r) ^ (-(4 : ℝ) / 3)) /
    (r ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3))

/-- Auxiliary integrated-weight function `f_I(r)` in the two-sided Bursian–Jaffé weight. -/
noncomputable def fI (r : ℝ) : ℝ :=
  ((3 / 2 : ℝ) * ((1 + r) ^ ((2 : ℝ) / 3) - r ^ ((2 : ℝ) / 3)) - (1 + r) ^ (-(1 : ℝ) / 3)) /
    (r ^ (-(1 : ℝ) / 3) - (1 + r) ^ (-(1 : ℝ) / 3))

/-- Linear Sturm–Picone operator `S_η[W] = ΔW + (4/3) (∇W·∇η)/η + (4/3) W (Δη)/η`. -/
noncomputable def sturmPiconeOp (η W : Point3 → ℝ) (x : Point3) : ℝ :=
  laplacian3 W x +
    (4 / 3 : ℝ) * (inner ℝ (grad3 W x) (grad3 η x) / η x) +
    (4 / 3 : ℝ) * W x * (laplacian3 η x / η x)

/-! ### 3. Physical parameters, bounded diode domain, and vacuum harmonic potential -/

/-- Positive physical parameters `(ε₀, e, m, V)` of a cold-emission diode. -/
structure PhysicalParams where
  ε₀ : ℝ
  e : ℝ
  m : ℝ
  V : ℝ
  hε₀ : 0 < ε₀
  he : 0 < e
  hm : 0 < m
  hV : 0 < V

/-- Bounded connected diode domain `Ω ⊂ ℝ³` with boundary partition `Γ₀ ∪ Γ₁ ∪ Γ_N`,
surface measures, outward unit normal `ν`, and the two textbook elliptic/integration inputs:
the Gauss–Green divergence theorem (Evans–Gariepy Thm. 4.6 / Grisvard Thm. 1.5.3.1) and the
weak maximum principle for mixed Dirichlet–Neumann problems (Gilbarg–Trudinger Thm. 8.1). -/
structure DiodeDomain where
  Ω : Set Point3
  Γ₀ : Set Point3
  Γ₁ : Set Point3
  ΓN : Set Point3
  σ₀ : Measure Point3
  σ₁ : Measure Point3
  σN : Measure Point3
  ν : Point3 → Point3
  isOpen_Ω : IsOpen Ω
  isConnected_Ω : IsConnected Ω
  isCompact_closure_Ω : IsCompact (closure Ω)
  measurableSet_Γ₀ : MeasurableSet Γ₀
  measurableSet_Γ₁ : MeasurableSet Γ₁
  measurableSet_ΓN : MeasurableSet ΓN
  Γ₀_sub : Γ₀ ⊆ closure Ω
  Γ₁_sub : Γ₁ ⊆ closure Ω
  ΓN_sub : ΓN ⊆ closure Ω
  finite_σ₀ : IsFiniteMeasure (σ₀.restrict Γ₀)
  finite_σ₁ : IsFiniteMeasure (σ₁.restrict Γ₁)
  finite_σN : IsFiniteMeasure (σN.restrict ΓN)
  norm_ν_le : ∀ x ∈ closure Ω, ‖ν x‖ ≤ 1
  /-- Textbook Gauss–Green divergence theorem on `Ω` (Evans–Gariepy Thm. 4.6 / Grisvard Thm. 1.5.3.1). -/
  gauss_green :
    ∀ F : Point3 → Point3,
      ContDiffOn ℝ 1 F Ω →
      ContinuousOn F (closure Ω) →
      IntegrableOn (div3 F) Ω volume →
      IntegrableOn (fun x => inner ℝ (F x) (ν x)) Γ₀ σ₀ →
      IntegrableOn (fun x => inner ℝ (F x) (ν x)) Γ₁ σ₁ →
      IntegrableOn (fun x => inner ℝ (F x) (ν x)) ΓN σN →
      ∫ x in Ω, div3 F x =
        (∫ x in Γ₀, inner ℝ (F x) (ν x) ∂σ₀) +
        (∫ x in Γ₁, inner ℝ (F x) (ν x) ∂σ₁) +
        (∫ x in ΓN, inner ℝ (F x) (ν x) ∂σN)
  /-- Textbook weak maximum principle for mixed Dirichlet–Neumann problems
  (Gilbarg–Trudinger Thm. 8.1): any `u ∈ C⁰(cl Ω) ∩ C²(Ω)` subharmonic on `{u > 0}`
  with `u ≤ 0` on `Γ₀ ∪ Γ₁` and normal derivative `0` on `Γ_N` (as interior limit)
  satisfies `u ≤ 0` on `cl Ω`. -/
  weak_max_principle :
    ∀ u : Point3 → ℝ,
      ContinuousOn u (closure Ω) →
      ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, 0 < u x → 0 ≤ laplacian3 u x) →
      (∀ x ∈ Γ₀, u x ≤ 0) →
      (∀ x ∈ Γ₁, u x ≤ 0) →
      (∀ x ∈ ΓN, Tendsto (fun y => inner ℝ (grad3 u y) (ν x)) (𝓝[Ω] x) (𝓝 0)) →
      ∀ x ∈ closure Ω, u x ≤ 0

/-- Vacuum harmonic potential `h` solving `Δh = 0` in `Ω`, `h|_{Γ₀} = 0`, `h|_{Γ₁} = 1`,
`∂_n h|_{Γ_N} = 0`, with vacuum capacitance `C_vac = ε₀ ∫_{Γ₁} ∂_n h dσ₁ > 0`. -/
structure VacuumPotential (D : DiodeDomain) (ε₀ : ℝ) where
  h : Point3 → ℝ
  Cvac : ℝ
  contOn_h : ContinuousOn h (closure D.Ω)
  contDiff_h : ContDiffOn ℝ 2 h D.Ω
  contOn_grad_h : ContinuousOn (grad3 h) (closure D.Ω)
  harmonic_h : ∀ x ∈ D.Ω, laplacian3 h x = 0
  h_pos : ∀ x ∈ D.Ω, 0 < h x
  h_lt_one : ∀ x ∈ D.Ω, h x < 1
  h_Γ₀ : ∀ x ∈ D.Γ₀, h x = 0
  h_Γ₁ : ∀ x ∈ D.Γ₁, h x = 1
  h_ΓN : ∀ x ∈ D.ΓN, inner ℝ (grad3 h x) (D.ν x) = 0
  grad_h_Γ₀_nonpos : ∀ x ∈ D.Γ₀, inner ℝ (grad3 h x) (D.ν x) ≤ 0
  grad_h_Γ₁_nonneg : ∀ x ∈ D.Γ₁, 0 ≤ inner ℝ (grad3 h x) (D.ν x)
  int_grad_h_Γ₀ : IntegrableOn (fun x => inner ℝ (grad3 h x) (D.ν x)) D.Γ₀ D.σ₀
  int_grad_h_Γ₁ : IntegrableOn (fun x => inner ℝ (grad3 h x) (D.ν x)) D.Γ₁ D.σ₁
  int_grad_h_ΓN : IntegrableOn (fun x => inner ℝ (grad3 h x) (D.ν x)) D.ΓN D.σN
  Cvac_pos : 0 < Cvac
  Cvac_eq : Cvac = ε₀ * ∫ x in D.Γ₁, inner ℝ (grad3 h x) (D.ν x) ∂D.σ₁

/-! ### 4. Steady kinetic unipolar flows (H1)–(H3) -/

/-- Steady cold-emission (`E₀ = 0`) non-relativistic unipolar kinetic flow obeying (H1)–(H3). -/
structure ColdKineticFlow (D : DiodeDomain) (P : PhysicalParams) where
  φ : Point3 → ℝ
  n : Point3 → ℝ
  J : Point3 → Point3
  f : Point3 → Measure Point3
  I : ℝ
  contOn_φ : ContinuousOn φ (closure D.Ω)
  contDiff_φ : ContDiffOn ℝ 2 φ D.Ω
  contOn_grad_φ : ContinuousOn (grad3 φ) (closure D.Ω)
  φ_Γ₀ : ∀ x ∈ D.Γ₀, φ x = 0
  φ_Γ₁ : ∀ x ∈ D.Γ₁, φ x = P.V
  φ_ΓN : ∀ x ∈ D.ΓN, inner ℝ (grad3 φ x) (D.ν x) = 0
  grad_φ_Γ₀_nonpos : ∀ x ∈ D.Γ₀, inner ℝ (grad3 φ x) (D.ν x) ≤ 0
  int_grad_φ_Γ₀ : IntegrableOn (fun x => inner ℝ (grad3 φ x) (D.ν x)) D.Γ₀ D.σ₀
  int_grad_φ_Γ₁ : IntegrableOn (fun x => inner ℝ (grad3 φ x) (D.ν x)) D.Γ₁ D.σ₁
  int_grad_φ_ΓN : IntegrableOn (fun x => inner ℝ (grad3 φ x) (D.ν x)) D.ΓN D.σN
  gauss_law : ∀ x ∈ D.Ω, laplacian3 φ x = (P.e / P.ε₀) * n x
  int_lap_φ : IntegrableOn (laplacian3 φ) D.Ω volume
  int_grad_sq_φ : IntegrableOn (fun x => ‖grad3 φ x‖ ^ 2) D.Ω volume
  finite_f : ∀ x ∈ D.Ω, IsFiniteMeasure (f x)
  n_eq : ∀ x ∈ D.Ω, n x = (f x Set.univ).toReal
  int_v : ∀ x ∈ D.Ω, Integrable (fun v : Point3 => v) (f x)
  J_eq : ∀ x ∈ D.Ω, J x = P.e • ∫ v, v ∂(f x)
  contDiff_J : ContDiffOn ℝ 1 J D.Ω
  contOn_J : ContinuousOn J (closure D.Ω)
  div_J : ∀ x ∈ D.Ω, div3 J x = 0
  J_ΓN : ∀ x ∈ D.ΓN, inner ℝ (J x) (D.ν x) = 0
  int_J_Γ₀ : IntegrableOn (fun x => inner ℝ (J x) (D.ν x)) D.Γ₀ D.σ₀
  int_J_Γ₁ : IntegrableOn (fun x => inner ℝ (J x) (D.ν x)) D.Γ₁ D.σ₁
  int_J_ΓN : IntegrableOn (fun x => inner ℝ (J x) (D.ν x)) D.ΓN D.σN
  I_eq : I = ∫ x in D.Γ₁, inner ℝ (J x) (D.ν x) ∂D.σ₁
  I_nonneg : 0 ≤ I
  energy_cap : ∀ x ∈ D.Ω, ∀ᵐ v ∂(f x), (1 / 2 : ℝ) * P.m * ‖v‖ ^ 2 ≤ P.e * φ x

/-- Steady cold-emission (`E₀ = 0`) relativistic unipolar Vlasov–Maxwell flow obeying (H1)–(H3). -/
structure RelKineticFlow (D : DiodeDomain) (P : PhysicalParams) (c : ℝ) where
  hc : 0 < c
  φ : Point3 → ℝ
  n : Point3 → ℝ
  J : Point3 → Point3
  f : Point3 → Measure Point3
  I : ℝ
  contOn_φ : ContinuousOn φ (closure D.Ω)
  contDiff_φ : ContDiffOn ℝ 2 φ D.Ω
  contOn_grad_φ : ContinuousOn (grad3 φ) (closure D.Ω)
  φ_Γ₀ : ∀ x ∈ D.Γ₀, φ x = 0
  φ_Γ₁ : ∀ x ∈ D.Γ₁, φ x = P.V
  φ_ΓN : ∀ x ∈ D.ΓN, inner ℝ (grad3 φ x) (D.ν x) = 0
  grad_φ_Γ₀_nonpos : ∀ x ∈ D.Γ₀, inner ℝ (grad3 φ x) (D.ν x) ≤ 0
  int_grad_φ_Γ₀ : IntegrableOn (fun x => inner ℝ (grad3 φ x) (D.ν x)) D.Γ₀ D.σ₀
  int_grad_φ_Γ₁ : IntegrableOn (fun x => inner ℝ (grad3 φ x) (D.ν x)) D.Γ₁ D.σ₁
  int_grad_φ_ΓN : IntegrableOn (fun x => inner ℝ (grad3 φ x) (D.ν x)) D.ΓN D.σN
  gauss_law : ∀ x ∈ D.Ω, laplacian3 φ x = (P.e / P.ε₀) * n x
  int_lap_φ : IntegrableOn (laplacian3 φ) D.Ω volume
  int_grad_sq_φ : IntegrableOn (fun x => ‖grad3 φ x‖ ^ 2) D.Ω volume
  finite_f : ∀ x ∈ D.Ω, IsFiniteMeasure (f x)
  n_eq : ∀ x ∈ D.Ω, n x = (f x Set.univ).toReal
  int_vel : ∀ x ∈ D.Ω, Integrable (fun p : Point3 => relVel P.m c p) (f x)
  J_eq : ∀ x ∈ D.Ω, J x = P.e • ∫ p, relVel P.m c p ∂(f x)
  contDiff_J : ContDiffOn ℝ 1 J D.Ω
  contOn_J : ContinuousOn J (closure D.Ω)
  div_J : ∀ x ∈ D.Ω, div3 J x = 0
  J_ΓN : ∀ x ∈ D.ΓN, inner ℝ (J x) (D.ν x) = 0
  int_J_Γ₀ : IntegrableOn (fun x => inner ℝ (J x) (D.ν x)) D.Γ₀ D.σ₀
  int_J_Γ₁ : IntegrableOn (fun x => inner ℝ (J x) (D.ν x)) D.Γ₁ D.σ₁
  int_J_ΓN : IntegrableOn (fun x => inner ℝ (J x) (D.ν x)) D.ΓN D.σN
  I_eq : I = ∫ x in D.Γ₁, inner ℝ (J x) (D.ν x) ∂D.σ₁
  I_nonneg : 0 ≤ I
  energy_cap :
    ∀ x ∈ D.Ω, ∀ᵐ p ∂(f x), (relGamma P.m c p - 1) * P.m * c ^ 2 ≤ P.e * φ x

/-! ### 5. Coarea slicing ([OT-3]), Sturm–Picone pairs, and geometric specializations -/

/-- Steady monoenergetic/capped injected-beam (`E₀ = e V₀ > 0`, `V ≥ 0`) non-relativistic
unipolar kinetic flow obeying (H1)–(H3), allowing arbitrary 3D virtual cathodes (`φ < 0`). -/
structure InjectedKineticFlow (D : DiodeDomain) (ε₀ e m V V₀ : ℝ) where
  hε₀ : 0 < ε₀
  he : 0 < e
  hm : 0 < m
  hV : 0 ≤ V
  hV₀ : 0 < V₀
  φ : Point3 → ℝ
  n : Point3 → ℝ
  J : Point3 → Point3
  f : Point3 → Measure Point3
  I : ℝ
  contOn_φ : ContinuousOn φ (closure D.Ω)
  contDiff_φ : ContDiffOn ℝ 2 φ D.Ω
  contOn_grad_φ : ContinuousOn (grad3 φ) (closure D.Ω)
  φ_Γ₀ : ∀ x ∈ D.Γ₀, φ x = 0
  φ_Γ₁ : ∀ x ∈ D.Γ₁, φ x = V
  φ_ΓN : ∀ x ∈ D.ΓN, inner ℝ (grad3 φ x) (D.ν x) = 0
  int_grad_φ_Γ₀ : IntegrableOn (fun x => inner ℝ (grad3 φ x) (D.ν x)) D.Γ₀ D.σ₀
  int_grad_φ_Γ₁ : IntegrableOn (fun x => inner ℝ (grad3 φ x) (D.ν x)) D.Γ₁ D.σ₁
  int_grad_φ_ΓN : IntegrableOn (fun x => inner ℝ (grad3 φ x) (D.ν x)) D.ΓN D.σN
  gauss_law : ∀ x ∈ D.Ω, laplacian3 φ x = (e / ε₀) * n x
  int_lap_φ : IntegrableOn (laplacian3 φ) D.Ω volume
  int_grad_sq_φ : IntegrableOn (fun x => ‖grad3 φ x‖ ^ 2) D.Ω volume
  finite_f : ∀ x ∈ D.Ω, IsFiniteMeasure (f x)
  n_eq : ∀ x ∈ D.Ω, n x = (f x Set.univ).toReal
  int_v : ∀ x ∈ D.Ω, Integrable (fun v : Point3 => v) (f x)
  J_eq : ∀ x ∈ D.Ω, J x = e • ∫ v, v ∂(f x)
  contDiff_J : ContDiffOn ℝ 1 J D.Ω
  contOn_J : ContinuousOn J (closure D.Ω)
  div_J : ∀ x ∈ D.Ω, div3 J x = 0
  J_ΓN : ∀ x ∈ D.ΓN, inner ℝ (J x) (D.ν x) = 0
  int_J_Γ₀ : IntegrableOn (fun x => inner ℝ (J x) (D.ν x)) D.Γ₀ D.σ₀
  int_J_Γ₁ : IntegrableOn (fun x => inner ℝ (J x) (D.ν x)) D.Γ₁ D.σ₁
  int_J_ΓN : IntegrableOn (fun x => inner ℝ (J x) (D.ν x)) D.ΓN D.σN
  I_eq : I = ∫ x in D.Γ₁, inner ℝ (J x) (D.ν x) ∂D.σ₁
  I_nonneg : 0 ≤ I
  energy_cap : ∀ x ∈ D.Ω, ∀ᵐ v ∂(f x), (1 / 2 : ℝ) * m * ‖v‖ ^ 2 ≤ e * (φ x + V₀)

/-- Textbook Federer coarea formula along the vacuum equipotentials `Σ_t = {h = t}`
(Evans–Gariepy Thm. 3.11) with level-set surface measures `μΣ t`. -/
structure CoareaSlicing (D : DiodeDomain) {ε₀ : ℝ} (H : VacuumPotential D ε₀) where
  muSlice : ℝ → Measure Point3
  supported_slice : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ᵐ x ∂(muSlice t), x ∈ D.Ω ∧ H.h x = t
  coarea_eq :
    ∀ g : Point3 → ℝ,
      IntegrableOn (fun x => g x * ‖grad3 H.h x‖) D.Ω volume →
      ∫ x in D.Ω, g x * ‖grad3 H.h x‖ =
        ∫ t in (0 : ℝ)..1, ∫ x, g x ∂(muSlice t)
  coarea_integrable_slice :
    ∀ g : Point3 → ℝ,
      IntegrableOn (fun x => g x * ‖grad3 H.h x‖) D.Ω volume →
      (∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), Integrable g (muSlice t)) ∧
        IntervalIntegrable (fun t => ∫ x, g x ∂(muSlice t)) volume 0 1
  coarea_ae_zero :
    ∀ g : Point3 → ℝ,
      (∀ x ∈ D.Ω, 0 ≤ g x) →
      IntegrableOn (fun x => g x * ‖grad3 H.h x‖) D.Ω volume →
      (∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ∀ᵐ x ∂(muSlice t), g x = 0) →
      ∀ᵐ x ∂(volume.restrict D.Ω), g x = 0
  ae_grad_h_ne_zero : ∀ᵐ x ∂(volume.restrict D.Ω), grad3 H.h x ≠ 0
  ae_grad_h_ne_zero_slice :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ∀ᵐ x ∂(muSlice t), grad3 H.h x ≠ 0

/-- Smooth approximating family `(W_ε, η_ε)` for Proposition 1(2) obeying `-S_{η_ε}[W_ε] ≥ 0`. -/
structure SturmPiconeFamily (D : DiodeDomain) where
  W : Point3 → ℝ
  η : Point3 → ℝ
  Wε : ℝ → Point3 → ℝ
  ηε : ℝ → Point3 → ℝ
  anodeFlux : ℝ
  anodeFluxε : ℝ → ℝ
  W_nonneg : ∀ x ∈ D.Ω, 0 ≤ W x
  η_pos : ∀ x ∈ D.Ω, 0 < η x
  contDiff_W : ContDiffOn ℝ 2 W D.Ω
  contDiff_η : ContDiffOn ℝ 2 η D.Ω
  contDiff_Wε : ∀ ε > 0, ContDiffOn ℝ 2 (Wε ε) D.Ω
  contOn_Wε : ∀ ε > 0, ContinuousOn (Wε ε) (closure D.Ω)
  contOn_grad_Wε : ∀ ε > 0, ContinuousOn (grad3 (Wε ε)) (closure D.Ω)
  contDiff_ηε : ∀ ε > 0, ContDiffOn ℝ 2 (ηε ε) D.Ω
  contOn_ηε : ∀ ε > 0, ContinuousOn (ηε ε) (closure D.Ω)
  contOn_grad_ηε : ∀ ε > 0, ContinuousOn (grad3 (ηε ε)) (closure D.Ω)
  Wε_nonneg : ∀ ε > 0, ∀ x ∈ closure D.Ω, 0 ≤ Wε ε x
  ηε_ge_eps : ∀ ε > 0, ∀ x ∈ closure D.Ω, ε ≤ ηε ε x
  Wε_Γ₁ : ∀ ε > 0, ∀ x ∈ D.Γ₁, Wε ε x = 0
  grad_Wε_Γ₀_nonneg : ∀ ε > 0, ∀ x ∈ D.Γ₀, 0 ≤ inner ℝ (grad3 (Wε ε) x) (D.ν x)
  grad_Wε_Γ₁_nonpos : ∀ ε > 0, ∀ x ∈ D.Γ₁, inner ℝ (grad3 (Wε ε) x) (D.ν x) ≤ 0
  grad_Wε_ΓN : ∀ ε > 0, ∀ x ∈ D.ΓN, inner ℝ (grad3 (Wε ε) x) (D.ν x) = 0
  grad_ηε_ΓN : ∀ ε > 0, ∀ x ∈ D.ΓN, inner ℝ (grad3 (ηε ε) x) (D.ν x) = 0
  int_grad_Wε_Γ₀ : ∀ ε > 0, IntegrableOn (fun x => inner ℝ (grad3 (Wε ε) x) (D.ν x)) D.Γ₀ D.σ₀
  int_grad_Wε_Γ₁ : ∀ ε > 0, IntegrableOn (fun x => inner ℝ (grad3 (Wε ε) x) (D.ν x)) D.Γ₁ D.σ₁
  int_grad_Wε_ΓN : ∀ ε > 0, IntegrableOn (fun x => inner ℝ (grad3 (Wε ε) x) (D.ν x)) D.ΓN D.σN
  int_grad_ηε_Γ₀ : ∀ ε > 0, IntegrableOn (fun x => inner ℝ (grad3 (ηε ε) x) (D.ν x)) D.Γ₀ D.σ₀
  int_grad_ηε_Γ₁ : ∀ ε > 0, IntegrableOn (fun x => inner ℝ (grad3 (ηε ε) x) (D.ν x)) D.Γ₁ D.σ₁
  int_grad_ηε_ΓN : ∀ ε > 0, IntegrableOn (fun x => inner ℝ (grad3 (ηε ε) x) (D.ν x)) D.ΓN D.σN
  int_lap_Wε : ∀ ε > 0, IntegrableOn (laplacian3 (Wε ε)) D.Ω volume
  int_lap_ηε : ∀ ε > 0, IntegrableOn (laplacian3 (ηε ε)) D.Ω volume
  sturm_picone_ineq : ∀ ε > 0, ∀ x ∈ D.Ω, sturmPiconeOp (ηε ε) (Wε ε) x ≤ 0
  anodeFluxε_eq : ∀ ε > 0, anodeFluxε ε = -∫ x in D.Γ₁, inner ℝ (grad3 (Wε ε) x) (D.ν x) ∂D.σ₁
  tendsto_Wε : ∀ x ∈ D.Ω, Tendsto (fun ε => Wε ε x) (𝓝[>] 0) (𝓝 (W x))
  tendsto_ηε : ∀ x ∈ D.Ω, Tendsto (fun ε => ηε ε x) (𝓝[>] 0) (𝓝 (η x))
  tendsto_grad_ηε : ∀ x ∈ D.Ω, Tendsto (fun ε => grad3 (ηε ε) x) (𝓝[>] 0) (𝓝 (grad3 η x))
  tendsto_anodeFlux : Tendsto anodeFluxε (𝓝[>] 0) (𝓝 anodeFlux)

/-- Planar cylindrical or periodic-slab diode geometry `Ω = D_cross × (0, d)` of area `A > 0`
and gap `d > 0`, where `h(x) = x₂ / d` and `C_vac = ε₀ A / d`. -/
structure PlanarGeometry (D : DiodeDomain) {ε₀ : ℝ} (H : VacuumPotential D ε₀) where
  A : ℝ
  d : ℝ
  hA : 0 < A
  hd : 0 < d
  h_eq_z : ∀ x ∈ closure D.Ω, H.h x = x 2 / d
  Cvac_planar : H.Cvac = ε₀ * A / d

/-- Gauss–Green divergence theorem on the two half-cylinders `Ω_L = {x ∈ Ω | x₂ < z_*}` and
`Ω_R = {x ∈ Ω | z_* < x₂}` separated by the horizontal split plane `Σ_* = {x ∈ Ω | x₂ = z_*}`,
used in Theorem 5(b). -/
structure SplitPlanarGreen (D : DiodeDomain) {ε₀ : ℝ} (H : VacuumPotential D ε₀)
    (G : PlanarGeometry D H) (zStar : ℝ) where
  hzStar_pos : 0 < zStar
  hzStar_lt : zStar < G.d
  ΩL : Set Point3
  ΩR : Set Point3
  midPlane : Set Point3
  σmid : Measure Point3
  ΩL_eq : ΩL = {x ∈ D.Ω | x 2 < zStar}
  ΩR_eq : ΩR = {x ∈ D.Ω | zStar < x 2}
  midPlane_sub : midPlane ⊆ D.Ω
  midPlane_z : ∀ x ∈ midPlane, x 2 = zStar
  ν_Γ₀ : ∀ x ∈ D.Γ₀, D.ν x = -(e3 2)
  ν_Γ₁ : ∀ x ∈ D.Γ₁, D.ν x = e3 2
  area_Γ₀ : (D.σ₀ D.Γ₀).toReal = G.A
  area_Γ₁ : (D.σ₁ D.Γ₁).toReal = G.A
  gauss_green_L :
    ∀ F : Point3 → Point3,
      ContDiffOn ℝ 1 F ΩL →
      ContinuousOn F (closure ΩL) →
      IntegrableOn (div3 F) ΩL volume →
      IntegrableOn (fun x => inner ℝ (F x) (D.ν x)) D.Γ₀ D.σ₀ →
      IntegrableOn (fun x => inner ℝ (F x) (e3 2)) midPlane σmid →
      (∀ x ∈ D.ΓN, inner ℝ (F x) (D.ν x) = 0) →
      ∫ x in ΩL, div3 F x =
        (∫ x in D.Γ₀, inner ℝ (F x) (D.ν x) ∂D.σ₀) +
        (∫ x in midPlane, inner ℝ (F x) (e3 2) ∂σmid)
  gauss_green_R :
    ∀ F : Point3 → Point3,
      ContDiffOn ℝ 1 F ΩR →
      ContinuousOn F (closure ΩR) →
      IntegrableOn (div3 F) ΩR volume →
      IntegrableOn (fun x => inner ℝ (F x) (D.ν x)) D.Γ₁ D.σ₁ →
      IntegrableOn (fun x => inner ℝ (F x) (-(e3 2))) midPlane σmid →
      (∀ x ∈ D.ΓN, inner ℝ (F x) (D.ν x) = 0) →
      ∫ x in ΩR, div3 F x =
        (∫ x in D.Γ₁, inner ℝ (F x) (D.ν x) ∂D.σ₁) +
        (∫ x in midPlane, inner ℝ (F x) (-(e3 2)) ∂σmid)
  vol_split :
    ∀ g : Point3 → ℝ,
      IntegrableOn g D.Ω volume →
      ∫ x in D.Ω, g x = (∫ x in ΩL, g x) + (∫ x in ΩR, g x)

/-! ### 6. Structures for Theorems 2(b), 3, Corollary 1, and Appendix A.5 -/

/-- Exact 1D radial Langmuir–Blodgett profile `φ_LB` on the open radial interval between `r₀`
and `r₁` (`κ = 2` for concentric spheres, `κ = 1` for coaxial cylinders). -/
structure LangmuirBlodgett1D where
  κ : ℕ
  r₀ : ℝ
  r₁ : ℝ
  cLB : ℝ
  V : ℝ
  φLB : ℝ → ℝ
  hr₀ : 0 < r₀
  hr₁ : 0 < r₁
  hne : r₀ ≠ r₁
  hcLB : 0 < cLB
  hV : 0 < V
  contDiff_φLB : ContDiffOn ℝ 2 φLB (Set.Ioo (min r₀ r₁) (max r₀ r₁))
  contOn_φLB : ContinuousOn φLB (Set.Icc (min r₀ r₁) (max r₀ r₁))
  contOn_deriv_φLB : ContinuousOn (deriv φLB) (Set.Icc (min r₀ r₁) (max r₀ r₁))
  φLB_pos : ∀ r ∈ Set.Ioo (min r₀ r₁) (max r₀ r₁), 0 < φLB r
  φLB_r₀ : φLB r₀ = 0
  deriv_φLB_r₀ : deriv φLB r₀ = 0
  φLB_r₁ : φLB r₁ = V
  ode_φLB :
    ∀ r ∈ Set.Ioo (min r₀ r₁) (max r₀ r₁),
      deriv (fun s => s ^ κ * deriv φLB s) r = cLB * (φLB r) ^ (-(1 : ℝ) / 2)

/-- Textbook modified Bessel pair `(I_ν, K_ν)` at order `ν = 1/6` (NIST DLMF Ch. 10:
Eq. 10.25.1, Eq. 10.28.2 Wronskian, Eq. 10.30.1–10.30.2 small-argument asymptotics). -/
structure ModifiedBesselOneSixth where
  bI : ℝ → ℝ
  bK : ℝ → ℝ
  bI_pos : ∀ s > 0, 0 < bI s
  bK_pos : ∀ s > 0, 0 < bK s
  diff_bI : ∀ s > 0, DifferentiableAt ℝ bI s
  diff_bK : ∀ s > 0, DifferentiableAt ℝ bK s
  wronskian : ∀ s > 0, bI s * deriv bK s - deriv bI s * bK s = -(1 / s)
  bI_small_arg :
    Tendsto (fun s : ℝ => bI s / (s / 2) ^ ((1 : ℝ) / 6)) (𝓝[>] 0)
      (𝓝 (1 / Real.Gamma ((7 : ℝ) / 6)))

/-- Reduced Bessel-`1/6` eigenfunction `v(t) = t^(-1/6) J_{1/6}(t)` solving
`v'' + (4/(3t)) v' + v = 0` with consecutive positive zeros `z_1 < z_2 < ⋯`, used in
Appendix A.5 and Corollary 1(i). -/
structure BesselOneSixthODE where
  v : ℝ → ℝ
  z : ℕ → ℝ
  contDiff_v : ContDiffOn ℝ 2 v (Set.Ioi (0 : ℝ))
  contOn_v : ContinuousOn v (Set.Ici (0 : ℝ))
  contOn_deriv_v : ContinuousOn (deriv v) (Set.Ici (0 : ℝ))
  v_zero_pos : 0 < v 0
  deriv_v_zero : deriv v 0 = 0
  ode_v : ∀ t > 0, deriv (deriv v) t + (4 / (3 * t)) * deriv v t + v t = 0
  z_zero : z 0 = 0
  z_strictMono : StrictMono z
  z_one_gt : (2.65 : ℝ) < z 1
  v_at_z : ∀ m ≥ 1, v (z m) = 0
  v_sign : ∀ m : ℕ, ∀ t ∈ Set.Ioo (z m) (z (m + 1)),
    if Even m then 0 < v t else v t < 0

/-- Bounded convex planar patch `S₀ ⊂ ℝ²` with area `A₀ > 0`, perimeter `P₀ ≥ 0`,
and the textbook planar Steiner formula for its `r`-parallel neighborhood. -/
structure ConvexPatchData where
  S₀ : Set Point2
  A₀ : ℝ
  P₀ : ℝ
  measurableSet_S₀ : MeasurableSet S₀
  hA₀ : 0 < A₀
  hP₀ : 0 ≤ P₀
  area_S₀ : volume.real S₀ = A₀
  steiner_area :
    ∀ r > 0,
      volume.real {x : Point2 | ∃ y ∈ S₀, dist x y ≤ r} =
        A₀ + P₀ * r + Real.pi * r ^ 2

end SpaceChargeLaw
