<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**All eight compared statements are conditional.** In a smooth, non-periodic setting, Lean proves two inequalities for potentials (Proposition 1) and six results for flows. The latter give the planar deficit and ceiling (Theorem 1), with one direction of rigidity when the anode is nonempty, the coarea bound (2(a)), relativistic bounds at each allowed exponent including both planar endpoints (4), and injected-beam bounds for each admissible split and for one balanced split (5(b)).

The proofs take Gauss–Green and the mixed maximum principle as explicit theorem inputs. Further hypotheses depend on the result. They include a nonpositive outward normal derivative for the approximating weights at the anode, coarea slicing, almost-everywhere nonvanishing of the vacuum gradient in volume and on almost every slice, two planar formulas and integration rules for split domains. The flow hypotheses include Gauss's law, current conservation and a kinetic energy cap.

The comparison omits periodic geometries, converse rigidity, weak traces with unbounded vacuum gradient, the radial current bounds of 2(b), the infinite-slab theorem and its corollary, Theorem 5(a), and the optimization, limits and numerical comparisons of 4 and 5(b). The library proves additional results under the hypotheses described below.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean 4.37.1 builds the solution with zero custom axioms and zero `sorry` | passed |
| nanoda | an independent proof checker (`nanoda 0.4.32`), run alongside Comparator | passed |
| Comparator | the eight named Lean theorem types match the challenge | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_space_charge_law/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 2 of the paper.
Lean 4 source: https://github.com/david44hello/paper_space_charge_law/tree/main/lean

# Lean 4 Formalization: The Child–Langmuir Law Caps Steady Cold Unipolar 3D Parallel-Plate Current in Any Static Magnetic Field

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_space_charge_law). The [eight statements](SpaceChargeLaw/Paper/Statements.lean) specify which hypotheses each result uses. For example, the paper derives the anode sign from the boundary behavior of the weights and gives the planar formulas from the geometry. Lean takes these facts as inputs where needed. The paper invokes analyticity and nonconstancy for the volume statement about the critical set and Sard's theorem for regular levels. The two nonvanishing conditions are separate hypotheses in `CoareaSlicing`.

## Exact Scope

The eight compared results use Lean's three standard axioms and the hypotheses in [Basic.lean](SpaceChargeLaw/Defs/Basic.lean) and [Statements.lean](SpaceChargeLaw/Paper/Statements.lean). The solution uses no custom axioms, including no cited axioms. Additional library results have their own hypotheses in the files linked below. The challenge leaves the eight proof bodies open for comparison with the solution.

The six flow statements share the following assumptions.

- The fields are non-periodic, with `φ, h ∈ C⁰(cl Ω) ∩ C²(Ω)`, continuous gradients on `cl Ω` and `J ∈ C¹(Ω) ∩ C⁰(cl Ω)`. The Laplacian of `φ`, its squared gradient norm and the specified boundary fluxes are integrable. The plates have potentials `0` and `V`. On the side walls `∂_n φ = 0` and `J·ν = 0`. Neither `φ` nor `h` needs a pointwise sign for its normal derivative on either plate.
- At each interior point, `n` is the total mass of a finite particle measure and `J` is `e` times its velocity integral. For relativistic particles the integrable quantity is velocity as a function of momentum. The total current `I ≥ 0` equals the anode flux of `J`. The records require Gauss's law, `∇·J = 0` and the energy cap directly. The full Vlasov and Maxwell systems and the magnetic-field equations are outside the formalization.
- The parameters `ε₀, e, m` are positive. Cold emission requires `V > 0` and the relativistic case also requires `c > 0`. Injection requires `V ≥ 0` and `V₀ > 0`. The hypotheses exclude jumps in `J` or `n` and infinite interior density, including a virtual cathode with `φ = -V₀` that passes current.

### Compared theorems (`RegistryChallenge.lean`, 8 declarations)

1. **Proposition 1 (`SpaceChargeLaw.Paper.prop_1_master_weighted`, `SpaceChargeLaw.Paper.prop_1_master_power_law`):** Master 3D Sturm–Picone / Hardy–Child–Langmuir inequalities for `V > 0` and potentials `φ ∈ C⁰(cl Ω) ∩ C²(Ω)` with `∇φ` continuous on `cl Ω`, `φ ≥ 0` on `cl Ω`, `Δφ ≥ 0` in `Ω`, `φ = 0` on `Γ₀`, `φ ≤ V` on `Γ₁`, `∂_n φ = 0` on `Γ_N`, and integrable `Δφ`, `‖∇φ‖²` on `Ω` (plus integrable `∂_n φ` on `Γ₀` in Part 2).
   - Part 2 (`prop_1_master_weighted`) assumes a `SturmPiconeFamily D`. For each positive `ε`, the approximants have integrable Laplacians in `Ω` and integrable normal fluxes on each boundary piece, and `∂_n W_ε ≤ 0` on `Γ₁`. The convergence of `W_ε, η_ε, ∇η_ε` holds at every interior point. The bound uses the scalar flux limit `S.anodeFlux`. Identifying this limit with the anode flux of `W` is a separate step. The cathode terms vanish with `δ^(1/2)` and `δ^(3/2)`, without a sign assumption on the outward normal derivatives at the cathode of `φ` or `W_ε`.
   - Part 1 (`prop_1_master_power_law`) requires `ε₀ > 0` and a vacuum potential. For `p ∈ [0, 1)` it gives the weight integral `(p + 1) / (2 (1 - p))`, integrability of the source term, integrability of the gradient term for `p > 0`, and the weighted bound. This proof uses smooth cutoffs (`chiCut`) from the adaptation of Appendix A.1.
2. **Theorem 1 (`SpaceChargeLaw.Paper.thm_1_planar_child_langmuir`):** Exact 3D planar Child–Langmuir deficit inequality (convergence of the deficit integral is not separately included in the Theorem 1 conclusion, though it follows from `prop_1_master_power_law` at `p = 1/2`), ceiling `I ≤ I_CL` for every such smooth non-periodic flow in a diode with positive `A, d`, `h = x₂ / d` on `cl Ω`, and `C_vac = ε₀ A / d` (for positive `A, d`, these are the two geometric identities required by `PlanarGeometry`; `CoareaSlicing` is assumed), and one-way rigidity: if `I = I_CL` (with `Γ₁` nonempty), then `φ = V (z/d)^(4/3)` everywhere in `Ω`, `J = J_CL e_3` a.e., and `f(x, ·)` is supported on `√(2eφ/m) e_3` a.e. Periodic slabs and the converse direction of rigidity are not formalized.
3. **Theorem 2(a) (`SpaceChargeLaw.Paper.thm_2a_curved_coarea`).** For `M(t) = peakVacGrad D H t = sup_{x ∈ Ω, h(x) = t} ‖∇h(x)‖`, Lean proves that `(t^(-1/3) - 1) / M(t)` is interval-integrable on `[0,1]` with strictly positive integral. Dividing `(2/9) √(2e/m) C_vac V^(3/2)` by this integral gives an upper bound on `I`. The result uses the actual supremum with no assumed envelope. The library proves measurability of `M` separately in `measurable_peakVacGrad`. The continuity of `∇h` on `cl Ω` excludes unbounded gradients, including those at singular electrode tips.
4. **Theorem 4 (`SpaceChargeLaw.Paper.thm_4a_relativistic_curved`, `SpaceChargeLaw.Paper.thm_4b_relativistic_planar`).** For each `p ∈ [0, 1/2]` the curved and planar bounds use the closed formula for `c_p`. In 4(a), `wp(p,t) / M(t)` is interval-integrable with strictly positive integral for the same `peakVacGrad` as in 2(a). In 4(b) the planar hypotheses are those of Theorem 1 with a relativistic flow. The endpoint bounds are `I ≤ I_CL` at `p = 1/2` and both `I ≤ 2 ε₀ c F(ψ_V) V A / d²` and `I < 2 ε₀ c V A / d²` at `p = 0`. No supremum characterization of `c_p`, minimization over `p` or asymptotic limit is asserted.
5. **Theorem 5(b) (`SpaceChargeLaw.Paper.thm_5b_optimized_family`, `SpaceChargeLaw.Paper.thm_5b_universal_ceiling`).** Both planar injected-beam bounds allow negative potential with finite continuous density and current. They require `PlanarGeometry` and `CoareaSlicing`. Each split requires `SplitPlanarGreen` at its height, a measurable split plane of finite measure, the two half-cylinder Gauss–Green formulas, plate normals `−e₃` and `e₃`, plate measures `A` and the volume split `vol_split`.
   - The two-sided bound holds for each `0 < z* < d` and `r_L, r_R > 0` satisfying `fB r_L / (z* / d) + fB r_R / (1 - z* / d) ≤ 0` with those split data. No infimum is taken.
   - The universal bound with coefficient `1369/1440` and the grounded bound `I ≤ (1369/160) I_CL(V₀)` at `V = 0` require the split data only at `z* = d V₀^(3/4) / (V₀^(3/4) + (V + V₀)^(3/4))`. The proof uses `r_L = r_R = 27/37`. The library proves `φ + V₀ ≥ 0` separately (`thm_5b_potential_nonneg`).

### Additional results proved in the library (not compared in `RegistryChallenge.lean`)

- **Lemma 1 (`SpaceChargeLaw/Proofs/Kinetic.lean`):** Automatic nonnegativity and vacuum upper bound `0 ≤ φ ≤ V h`, pointwise non-relativistic and relativistic kinetic current bounds, and the equipotential flux bound `I ≤ ∫_{Σ_t} ‖J‖ dA` for almost every `t ∈ (0, 1)`.
- **Appendix A.1** ([MasterIdentity.lean](SpaceChargeLaw/Proofs/MasterIdentity.lean)). Gauss–Green applied to `h ∇h` gives the vacuum Dirichlet energy identity. The smooth concave cutoff `chiCut` gives the two layer energy identities at widths in `(0, 1]`. The lemma `cathode_normal_sign_cutoff` shows that the weighted volume integral of `⟨∇φ, ∇h⟩` in the cathode layer is nonnegative. This integral inequality enters the regularized power-law bound `master_reg_bound_delta_cutoff`.
- **Theorem 2(b) components** ([`CurvedLB.lean`](SpaceChargeLaw/Proofs/CurvedLB.lean)). These results are outside the eight compared statements.
  - **Radial equation.** Three results take a `LangmuirBlodgett1D` profile as input. They are the linearization identity (`thm_2b_lb_linearization`, for `y` of class `C²` in the interior), the result for concentric spheres (`thm_2b_lb_spheres`, `κ = 2`) and the result for converging coaxial cylinders (`thm_2b_lb_converging_cyl`, `κ = 1`, `r₁ < r₀`).
  - **Converging cylinders.** The positivity conclusion applies to a solution `y` of the linearized equation that is `C²` on `(r₁, r₀)`, with `y` continuous on `[r₁, r₀]`, `y'` continuous on `[r₁, r₀)`, `y(r₁) = 0` and `y'(r₁) > 0`.
  - **Diverging coaxial cylinders.** In logarithmic coordinates, `thm_2b_lb_diverging_cyl` assumes a positive `C²` profile `Φ` solving `Φ'' = (4/9) exp(s) Φ^(-1/2)` and a `C²` solution `y_sub` of `y'' + (2/9) exp(s) Φ^(-3/2) y = 0` on `s > 0`. It assumes `s_conj > 0`, `y_sub > 0` on `(0, s_conj)` and `y_sub(s_conj) = 0`. With `g = Φ' − (2/3) Φ`, it also assumes `W(g, y_sub) = 4/9` at one positive point and `g / y_sub → +∞` as `s → 0⁺`.
    For `0 < s₁ < s_conj` the theorem constructs a linear combination of the two solutions `g` and `y_sub` that is positive on `(0, s₁)` and zero at `s₁` (without stating the ODE for the combination itself). For `s₁ > s_conj` it proves that no real linear combination `c₁ g + c₂ y_sub` vanishing at `s₁` stays positive on `(0, s₁)`. It does not prove that these two functions span all solutions.
  - **Abstract 3D ceiling.** `thm_2b_lb_3d_ceiling` takes a `SturmPiconeFamily`, `wInt > 0` and a slicing bound `I · wInt ≤ ∫ W ‖J‖`. The library does not connect the 1D results to this ceiling to prove `I ≤ I_LB` for spheres or cylinders.
- **Theorem 3, Appendix A.5 and Corollary 1** ([BesselPatch.lean](SpaceChargeLaw/Proofs/BesselPatch.lean)).
  - For the vertical-mode expression defined from the supplied `ModifiedBesselOneSixth` data, the library derives the anode slope from the assumed Wronskian for `d, k > 0`, its small-`k` limit `(1/3) d^(-4/3)` for the negative derivative, and the zero-mode integral `(1/2) d^(2/3)`.
  - On a bounded domain, `thm_3_patch_capacity_3d` takes a measurable patch `S₀`, an independent area parameter `A₀ > 0`, `d > 0` and `Mρ ≥ 0`. It assumes a `SturmPiconeFamily` with anode flux `(1/3) d^(-4/3) Mρ`, the identity `I = ∫_{S₀} Jz`, a function `KdRho ≥ (1/2) d^(2/3)` on the patch, three integrability conditions and a slicing inequality. The slab kernel is left unconstructed.
  - From `BesselOneSixthODE` the private lemma `app_a5_step_i` proves `z_{k+1} - z_k > 3` for `k ≥ 1`. The theorem `app_a5_spectral_positivity` uses it to prove that the half-wave areas are positive and strictly decreasing and that `∫_0^{z_n} v > 0` for `n ≥ 1`. The coefficient `c_n` is left undefined.
  - For strips, `cor_1_strip_bound` takes `d, W > 0`, positive coefficients, strictly increasing frequencies with `λ₀ > 0` and two series summable for every `s > 0`. It gives a tail estimate, an algebraic lower bound and a mass ratio. For convex patches, `cor_1_convex_patch_bound` takes the Steiner data and a nonnegative integrable kernel with a prescribed disk mass, and gives covering and a mass ratio. The strip convolution and the physical current bounds remain outside these results.
- **Theorem 5(a) (`SpaceChargeLaw/Proofs/HullJaffe.lean`):** Crossed-field Hull cutoff (`b > 1 ⟹ I = 0`) and magnetically insulated ceiling `I / I_CL ≤ hullCeiling b` for `0 ≤ b ≤ 1` for smooth flows obeying the post-conservation inequality `hcanon` (`(1/2) m (v_0^2 + v_2^2) + (1/2) m (e B_0 x_2 / m)^2 ≤ e φ`) with `J·ν = 0` on all side walls (the paper's `y`-periodic cell is not modeled). Separate scalar results give `hullCeiling 0 = 1`, strict decrease on `[0, 1]`, and the exact Euler Beta–Gamma value at `1`: `hullCeiling 1 = (2 Γ(2/3) √π / Γ(7/6) - 4)⁻¹` (the left-hand limit `M(1⁻)` is not formalized).

## Assumed Inputs and Unformalized Material

The following records in `SpaceChargeLaw/Defs/Basic.lean` specify the geometric and analytic inputs. The individual library results above may require further hypotheses.

- **Gauss–Green divergence theorem** on bounded domains and, for test fields with zero normal flux on the side walls, on both half-cylinders (`DiodeDomain.gauss_green`, `SplitPlanarGreen.gauss_green_L`/`R`; assumed for the given measurable subsets `Γ₀, Γ₁, Γ_N ⊆ cl Ω`, finite restricted boundary measures `σ₀.restrict Γ₀`, `σ₁.restrict Γ₁`, `σN.restrict Γ_N`, and vector field `ν` with `‖ν‖ ≤ 1`; Lean does not require the boundary pieces to be disjoint or cover `∂Ω`).
- **Mixed Dirichlet–Neumann weak maximum principle** (`DiodeDomain.weak_max_principle`: any `u ∈ C⁰(cl Ω) ∩ C²(Ω)` subharmonic on `{u > 0}` with `u ≤ 0` on `Γ₀ ∪ Γ₁` and interior normal-derivative limit `0` on `Γ_N` satisfies `u ≤ 0` on `cl Ω`).
- **Vacuum potential properties** (`VacuumPotential`: existence of harmonic `h`, `0 < h < 1` in `Ω`, `h = 0` on `Γ₀`, `h = 1` on `Γ₁`, `∂_n h = 0` on `Γ_N`, and `C_vac = ε₀ ∫_{Γ₁} ∂_n h dσ₁ > 0`; no pointwise normal-derivative sign on `Γ₀`/`Γ₁` is assumed).
- **Slicing.** `CoareaSlicing` supplies slice support, the coarea identity, slice integrability and transfer of almost-everywhere vanishing from slices to volume. It also requires `∇h ≠ 0` almost everywhere in volume and almost everywhere on almost every slice. The compared planar results take this record too, along with `h = z/d` on the closure and `C_vac = ε₀ A/d` for positive `A,d`. The split formulas in 5(b) also require `SplitPlanarGreen.vol_split`.
- **Library inputs for Theorem 2(b).** The [`LangmuirBlodgett1D` profile](SpaceChargeLaw/Defs/Basic.lean#L461-L482) has distinct positive radii `r₀, r₁` and positive constants `cLB, V`. On the open interval between the radii, the positive `C²` function `φLB` solves `(r^κ φLB')' = cLB φLB^(-1/2)`. Both `φLB` and `φLB'` are continuous on the closed interval between the radii, with `φLB(r₀) = φLB'(r₀) = 0` and `φLB(r₁) = V`. The diverging cylinder result takes `Φ` and `y_sub` directly as described above.
- **Other library inputs** include abstract positive differentiable functions `bI, bK` with an assumed Wronskian and small-argument asymptotic for `bI` (`ModifiedBesselOneSixth`, satisfied by canonical `I_{1/6}, K_{1/6}`; NIST DLMF Eqs. 10.28.2, 10.30.1), abstract reduced Bessel-`1/6` ODE data (`BesselOneSixthODE`: `C²` on `(0,∞)` with `v` and `v′` continuous on `[0,∞)`, `v(0) > 0` up to positive scaling, `v'(0) = 0`, ODE, ordered positive zeros `z_m` with `z₁ > 2.65`, and alternating signs on `(z_m, z_{m+1})`; NIST DLMF Sec. 10.21), and planar Steiner parallel-body area formula (`ConvexPatchData.steiner_area`).

The `δ ↓ 0` and `ε ↓ 0` regularization limits use Fatou's lemma from Mathlib, and the Theorem 5(a) Euler Beta–Gamma value at `1` is proved directly from Mathlib.

Not formalized: periodic slabs/cells (Theorems 1, 4(b), 5(a), 5(b)); flows with jumps of `J` or `n` inside `Ω` or interior points where `n` is infinite (e.g., turning surfaces or a virtual cathode at `φ = -V₀` passing current); the introduction's general-domain deficit inequality `eq:intro-deficit` as a separate compared theorem; the converse direction of Theorem 1 rigidity; diodes with unbounded `∇h` (sharp tips, re-entrant corners, or electrode–wall corners above 90°) and weak `H¹` Lipschitz traces without continuous closure gradients (Appendix A.1); the final 3D current bounds `I ≤ I_LB` for spheres and cylinders and the endpoint `s₁ = s_conj` in Theorem 2(b); the unbounded-slab Bessel kernel construction in Theorem 3 and current bounds in Corollary 1; the supremum characterization of `c_p` in Theorem 4, minimization over `p` and the `ratio → 1` limits and `≤ 1.255` numerical comparison in Theorem 4(b); the left-hand limit `M(1⁻)` in Theorem 5(a); minimization over admissible splits, the `V₀ → 0⁺` limit `4/9` and numerical comparisons (`≤ 7.0%` of Jaffé, `6.96%` of Bursian) in Theorem 5(b) (`φ + V₀ ≥ 0` in Theorem 5(b) is proved in the library only); the three remarks (equality at vacuum, finite `B_z`, coaxial Hull cutoff); numerical evaluations (`R_conj ≈ 333.3773` in Appendix A.2, Appendix A.3 2D3V particle simulations, Appendix A.4, numerical tables); and Section 4 discussion and open problems.

See [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the claim-by-claim map and [WHAT_TO_READ.md](WHAT_TO_READ.md) for the proof architecture and definition details. `RegistryChallenge.lean` states the eight compared theorems together with all definitions they reference, importing Mathlib only, for independent verification with `lake comparator`.

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It verifies the frozen statement hashes (`FROZEN_STATEMENTS_SHA256SUMS`), scans every Lean source for forbidden constructs (allowing exactly the eight open theorem bodies in `RegistryChallenge.lean`), builds `SpaceChargeLaw` and `RegistrySolution`, and confirms that every mapped declaration depends only on Lean's three standard axioms. It ends with:

       Audited 31 distinct declarations across 21 mapped rows (0 unmapped).
       PASS All mapped declarations use only permitted kernel axioms.
       PASS Build, source scan and mapped declaration audit.

3. To print Lean's axiom reports directly for the eight compared theorems, run `lake env lean PrintAxioms.lean`. To compare `RegistryChallenge.lean` against `RegistrySolution.lean` with `lake comparator`, run:

       lake comparator --config=comparator.json
       lake comparator --config=comparator.json --paranoid

Copyright (C) Dave Goel 2026–now. All rights reserved in the new comments and documentation. Earlier material, including all proof code, retains the Apache License, Version 2.0. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE).
