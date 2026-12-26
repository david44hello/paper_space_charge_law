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

end SpaceChargeLaw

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
      S.anodeFlux * V ^ ((3 : ℝ) / 2) := by
  sorry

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
      V ^ (p + 1) * (H.Cvac / ε₀) := by
  sorry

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
        v = Real.sqrt (2 * P.e * F.φ x / P.m) • e3 2)) := by
  sorry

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
      (H.Cvac * P.V ^ ((3 : ℝ) / 2) / ∫ t in (0 : ℝ)..1, (t ^ (-(1 : ℝ) / 3) - 1) / M t) := by
  sorry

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
      (relCp p ψV * ψV ^ (p + 1) / ((p + 1) * ∫ t in (0 : ℝ)..1, wp p t / M t)) := by
  sorry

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
    F.I < 2 * P.ε₀ * c * P.V * G.A / G.d ^ 2 := by
  sorry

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
        ((3 / 2 : ℝ) * (fI rL * (zStar / G.d) + fI rR * (1 - zStar / G.d)))) := by
  sorry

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
    (V = 0 → F.I ≤ (1369 / 160 : ℝ) * I_CL ε₀ e m V₀ G.d G.A) := by
  sorry

end SpaceChargeLaw.Paper
