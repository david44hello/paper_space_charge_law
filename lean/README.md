<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Eight statements covering Proposition 1, Theorem 1, Theorem 2(a), Theorem 4, and Theorem 5(b) of the paper are proved and compared in Lean 4 from Lean's three standard axioms and explicit typed inputs (textbook Gauss–Green, mixed weak maximum principle, and Federer coarea, plus classical regularity, boundary-sign, and slice-envelope integrability steps of this paper's own proof — `φ, h ∈ C²(Ω)`, `∇φ, ∇h` continuous on `cl Ω`, `J ∈ C¹(Ω) ∩ C⁰(cl Ω)`, `∂_n φ = 0` and `J·ν = 0` on `Γ_N`, `I ≥ 0`, and pointwise normal-derivative signs on `Γ₀`/`Γ₁` — assumed as structure fields or theorem hypotheses rather than proved in Lean). Theorem 1 rigidity is proved in one direction (`I = I_CL → ...`). Lemma 1, Theorem 5(a) (under `hcanon` with `J·ν = 0` on side walls), and supporting analytical results for Theorem 2(b), Theorem 3, Corollary 1, and Appendix A.5 are proved in the library and are not compared in `RegistryChallenge.lean`.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs build under Lean 4.37.1 with zero custom axioms and zero `sorry` | passed |
| nanoda | an independent proof checker (`nanoda 0.4.32`), run alongside Comparator | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_space_charge_law/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 2 of the paper.
Lean 4 source: https://github.com/david44hello/paper_space_charge_law/tree/main/lean

# Lean 4 Formalization: The Child–Langmuir Law Caps Steady Cold Unipolar 3D Parallel-Plate Current in Any Static Magnetic Field

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_space_charge_law). Eight compared statements (Proposition 1, Theorem 1, Theorem 2(a), Theorem 4, and Theorem 5(b)) are proved in Lean 4 from Lean's three standard axioms and explicit typed inputs (Gauss–Green divergence theorem, mixed Dirichlet–Neumann weak maximum principle, Federer coarea formula, and smooth non-periodic regularity, boundary-sign, and integrability steps of this paper's own proof, passed as structure fields or theorem hypotheses rather than proved in Lean); periodic slabs, Theorem 2(b) current bounds, Theorem 3/Corollary 1 current bounds, and sharp-tip weak `H¹` proofs are not formalized.

## Exact Scope

Every declaration below is proved in Lean 4.37.1 from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and the explicit typed structure fields and theorem hypotheses listed below, with zero custom axioms and zero `sorry`. All flow theorems assume smooth, non-periodic fields (`φ, h ∈ C²(Ω)` with `∇φ, ∇h` continuous on `cl Ω`; `J ∈ C¹(Ω) ∩ C⁰(cl Ω)`) obeying Gauss's law, `∇·J = 0`, and the kinetic energy cap `energy_cap`, with `∂_n φ = 0` and `J·ν = 0` on the side walls `Γ_N`, `I ≥ 0`, and, for cold flows, `∂_n φ ≤ 0` on `Γ₀`. Jumps of `J` or `n` inside `Ω` (for example at an emitter patch edge) are excluded, and the Vlasov, Maxwell, and magnetic-field equations are not stated in Lean.

### Compared theorems (`RegistryChallenge.lean`, 8 declarations)

1. **Proposition 1 (`SpaceChargeLaw.Paper.prop_1_master_weighted`, `SpaceChargeLaw.Paper.prop_1_master_power_law`):** Master 3D Sturm–Picone / Hardy–Child–Langmuir identity for Sturm–Picone test families `SturmPiconeFamily D` (whose approximations also assume the extra cathode outward normal-derivative sign `∂_n W_ε ≥ 0` on `Γ₀`, which the paper does not need, as well as `∂_n W_ε ≤ 0` on `Γ₁`, pointwise convergence of `W_ε, η_ε, ∇η_ε` everywhere in `Ω` rather than a.e., and the anode flux limit `S.anodeFlux`) and for the power-law family `p ∈ [0, 1)` with exact weight integral `(p + 1) / (2 (1 - p))`.
2. **Theorem 1 (`SpaceChargeLaw.Paper.thm_1_planar_child_langmuir`):** Exact 3D planar Child–Langmuir deficit inequality, ceiling `I ≤ I_CL` for every such smooth non-periodic flow in a diode with `h = x₂ / d` on `cl Ω` and `C_vac = ε₀ A / d` (this is all that `PlanarGeometry` requires in Lean; `A` is the parameter in that formula, and `CoareaSlicing` is assumed), and one-way rigidity: if `I = I_CL` (with `Γ₁` nonempty), then `φ = V (z/d)^(4/3)` everywhere in `Ω`, `J = J_CL e_3` a.e., and `f(x, ·)` is supported on `√(2eφ/m) e_3` a.e. Periodic slabs and the converse direction of rigidity are not formalized.
3. **Theorem 2(a) (`SpaceChargeLaw.Paper.thm_2a_curved_coarea`):** Arbitrary-3D coarea ceiling `I ≤ (2/9) √(2e/m) C_vac V^(3/2) / ∫_0^1 (t^(-1/3) - 1) / M(t) dt` for any real function `M` that is positive on `(0, 1)`, bounds `‖∇h‖ ≤ M(t)` a.e. on `Σ_t`, is bounded above on some compact `[t₁, t₂] ⊂ (0, 1)`, and has `(t^(-1/3) - 1) / M(t)` assumed integrable on `[0, 1]`. Because `∇h` is assumed continuous up to `cl Ω`, every diode with unbounded `∇h` (including sharp tips, re-entrant corners, or electrode–wall junctions with angle above 90°) is excluded.
4. **Theorem 4 (`SpaceChargeLaw.Paper.thm_4a_relativistic_curved`, `SpaceChargeLaw.Paper.thm_4b_relativistic_planar`):** Arbitrary-3D (for any positive `M` bounding `‖∇h‖ ≤ M(t)` a.e. on `Σ_t` with `wp(p, t) / M(t)` assumed integrable and positively integrated on `[0, 1]`, with `∇h` continuous on `cl Ω`) and non-periodic planar (`h = x₂ / d`, `C_vac = ε₀ A / d`, with `CoareaSlicing`) relativistic ceilings for smooth flows obeying Gauss's law, `∇·J = 0`, and the relativistic energy cap for all `p ∈ [0, 1/2]` using the paper's closed-form `c_p`, yielding the bounds `I ≤ I_CL` at `p = 1/2` and `I ≤ 2 ε₀ c F(ψ_V) V A / d² < 2 ε₀ c V A / d²` at `p = 0` (no asymptotic limit `ψ_V → 0` or `ψ_V → ∞` is stated).
5. **Theorem 5(b) (`SpaceChargeLaw.Paper.thm_5b_optimized_family`, `SpaceChargeLaw.Paper.thm_5b_universal_ceiling`):** Optimized two-sided and universal closed-form `1369/1440` (and grounded drift `1369/160` at `V = 0`) 3D non-periodic planar Bursian–Jaffé injected-beam ceilings allowing `φ < 0`, assuming `SplitPlanarGreen` at the split height `z*` (Gauss–Green on both half-cylinders `Ω_L, Ω_R`, normals `∓e₃` on `Γ₀`/`Γ₁`, both plates of measure `A`, the volume-integral split `vol_split`, and a measurable split plane of finite measure; for the universal closed form, at `z* = d V₀^(3/4) / (V₀^(3/4) + (V + V₀)^(3/4))`). The bound holds for each admissible `(z*, r_L, r_R)` (no infimum is taken); `φ + V₀ ≥ 0` is proved separately in the library (`thm_5b_potential_nonneg`).

### Additional results proved in the library (not compared in `RegistryChallenge.lean`)

- **Lemma 1 (`SpaceChargeLaw/Proofs/Kinetic.lean`):** Automatic nonnegativity and vacuum upper bound `0 ≤ φ ≤ V h`, pointwise non-relativistic and relativistic kinetic current bounds, and the equipotential flux bound `I ≤ ∫_{Σ_t} ‖J‖ dA` for almost every `t ∈ (0, 1)`.
- **Theorem 2(b) components** ([`CurvedLB.lean`](SpaceChargeLaw/Proofs/CurvedLB.lean)). These results are outside the eight compared statements.
  - **Radial equation.** Three results take a `LangmuirBlodgett1D` profile as input. They are the linearization identity (`thm_2b_lb_linearization`, for `y` of class `C²` in the interior), the result for concentric spheres (`thm_2b_lb_spheres`, `κ = 2`) and the result for converging coaxial cylinders (`thm_2b_lb_converging_cyl`, `κ = 1`, `r₁ < r₀`).
  - **Converging cylinders.** The positivity conclusion applies to a solution `y` of the linearized equation that is `C²` on `(r₁, r₀)`, with `y` continuous on `[r₁, r₀]`, `y'` continuous on `[r₁, r₀)`, `y(r₁) = 0` and `y'(r₁) > 0`.
  - **Diverging coaxial cylinders.** In logarithmic coordinates, `thm_2b_lb_diverging_cyl` assumes a positive `C²` profile `Φ` solving `Φ'' = (4/9) exp(s) Φ^(-1/2)` and a `C²` solution `y_sub` of `y'' + (2/9) exp(s) Φ^(-3/2) y = 0` on `s > 0`. It assumes `s_conj > 0`, `y_sub > 0` on `(0, s_conj)` and `y_sub(s_conj) = 0`. With `g = Φ' − (2/3) Φ`, it also assumes `W(g, y_sub) = 4/9` at one positive point and `g / y_sub → +∞` as `s → 0⁺`.
    For `0 < s₁ < s_conj` the theorem constructs a solution positive on `(0, s₁)` and zero at `s₁`. For `s₁ > s_conj` it proves that no real linear combination `c₁ g + c₂ y_sub` vanishing at `s₁` stays positive on `(0, s₁)`. It does not prove that these two functions span all solutions.
  - **Abstract 3D ceiling.** `thm_2b_lb_3d_ceiling` takes a `SturmPiconeFamily`, `wInt > 0` and a slicing bound `I · wInt ≤ ∫ W ‖J‖`. The library does not connect the 1D results to this ceiling to prove `I ≤ I_LB` for spheres or cylinders.
- **Theorem 3, Appendix A.5, and Corollary 1 components (`SpaceChargeLaw/Proofs/BesselPatch.lean`):** Modified-Bessel-`1/6` anode Wronskian slope, small-`k` limit `(1/3) d^(-4/3)`, and zero-mode integral `(1/2) d^(2/3)`; conditional capacity bound `thm_3_patch_capacity_3d` on a bounded domain taking the weight family, anode flux `(1/3) d^(-4/3) M_ρ`, and slicing inequality as hypotheses (the slab Bessel kernel `K_d` is not constructed); proof from `BesselOneSixthODE` (`app_a5_spectral_positivity`) of strict half-wave decay `A₁ > A₂ > ⋯ > 0` and positivity of all partial integrals `∫_0^{z_n} v > 0` (`c_n` itself is not defined); and for Corollary 1, abstract tail and Steiner mass-ratio inequalities, convex-patch covering (`cor_1_convex_patch_bound`), and for strips (`cor_1_strip_bound`) the final lower-bound inequality on the right-hand side of the paper's formula for `K * ρ` without defining the convolution or bounding current.
- **Theorem 5(a) (`SpaceChargeLaw/Proofs/HullJaffe.lean`):** Crossed-field Hull cutoff (`b > 1 ⟹ I = 0`) and magnetically insulated ceiling `I / I_CL ≤ hullCeiling b` for smooth flows obeying the post-conservation inequality `hcanon` with `J·ν = 0` on all side walls (the paper's `y`-periodic cell is not modeled), together with `hullCeiling 0 = 1`, strict decrease on `[0, 1]`, and the exact Euler Beta–Gamma value `hullCeiling 1 = (2 Γ(2/3) √π / Γ(7/6) - 4)⁻¹`.

## Assumed Inputs and Unformalized Material

In addition to smooth non-periodic regularity (`φ, h ∈ C²(Ω)` with `∇φ, ∇h` continuous on `cl Ω`, `J ∈ C¹(Ω) ∩ C⁰(cl Ω)`), the structures in `SpaceChargeLaw/Defs/Basic.lean` carry standard geometric-analysis inputs and boundary properties explicitly as typed fields (never as custom axioms):

- **Gauss–Green divergence theorem** on bounded domains and half-cylinders (`DiodeDomain.gauss_green`, `SplitPlanarGreen.gauss_green_L`/`R`; assumed for the given measurable subsets `Γ₀, Γ₁, Γ_N ⊆ cl Ω`, finite measures `σ₀, σ₁, σN`, and vector field `ν` with `‖ν‖ ≤ 1`; Lean does not require the boundary pieces to be disjoint or cover `∂Ω`).
- **Mixed Dirichlet–Neumann weak maximum principle** (`DiodeDomain.weak_max_principle`: any `u ∈ C⁰(cl Ω) ∩ C²(Ω)` subharmonic on `{u > 0}` with `u ≤ 0` on `Γ₀ ∪ Γ₁` and interior normal-derivative limit `0` on `Γ_N` satisfies `u ≤ 0` on `cl Ω`).
- **Vacuum potential properties** (`VacuumPotential`: existence of harmonic `h`, `0 < h < 1` in `Ω`, and boundary normal-derivative signs `∂_n h ≤ 0` on `Γ₀`, `∂_n h ≥ 0` on `Γ₁`) and cathode normal-derivative sign `∂_n φ ≤ 0` on `Γ₀`.
- **Federer coarea formula and a.e. nonvanishing of `∇h`** (`CoareaSlicing`, assumed also in the planar theorems instead of deriving slicing from Fubini–Tonelli) and the half-cylinder volume-integral split `SplitPlanarGreen.vol_split`.
- **Library inputs for Theorem 2(b).** The [`LangmuirBlodgett1D` profile](SpaceChargeLaw/Defs/Basic.lean#L462-L483) has distinct positive radii `r₀, r₁` and positive constants `cLB, V`. On the open interval between the radii, the positive `C²` function `φLB` solves `(r^κ φLB')' = cLB φLB^(-1/2)`. Both `φLB` and `φLB'` are continuous on the closed interval between the radii, with `φLB(r₀) = φLB'(r₀) = 0` and `φLB(r₁) = V`. The diverging cylinder result takes `Φ` and `y_sub` directly as described above.
- **Other library inputs** include the modified Bessel `1/6` Wronskian and small-argument asymptotics (`ModifiedBesselOneSixth`; NIST DLMF Eqs. 10.28.2, 10.30.1), reduced Bessel-`1/6` ODE with `z₁ > 2.65` (`BesselOneSixthODE`; NIST DLMF Sec. 10.21), and planar Steiner parallel-body area formula (`ConvexPatchData.steiner_area`).

The `δ ↓ 0` and `ε ↓ 0` regularization limits use Fatou's lemma from Mathlib, and the Theorem 5(a) Euler Beta–Gamma integral identity is proved directly from Mathlib.

Not formalized: periodic slabs/cells (Theorems 1, 4(b), 5(a), 5(b)); flows with jumps of `J` or `n` inside `Ω`; the converse direction of Theorem 1 rigidity; diodes with unbounded `∇h` (sharp tips, re-entrant corners, or electrode–wall corners above 90°) and weak `H¹` Lipschitz traces (Appendix A.1); the final 3D current bounds `I ≤ I_LB` for spheres and cylinders and the endpoint `s₁ = s_conj` in Theorem 2(b); the unbounded-slab Bessel kernel construction in Theorem 3 and current bounds in Corollary 1; the `ratio → 1` limits in Theorem 4(b) and the `V₀ → 0⁺` limit `4/9` in Theorem 5(b) (`φ + V₀ ≥ 0` in Theorem 5(b) is proved in the library only); the three remarks (equality at vacuum, finite `B_z`, coaxial Hull cutoff); numerical evaluations (`R_conj ≈ 333.3773` in Appendix A.2, Appendix A.3 2D3V particle simulations, Appendix A.4, numerical tables); and Section 4 discussion and open problems.

See [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the claim-by-claim map and [WHAT_TO_READ.md](WHAT_TO_READ.md) for the proof architecture and definition details. `RegistryChallenge.lean` states the eight compared theorems together with all definitions they reference, importing Mathlib only, for independent verification with `lake comparator`.

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It verifies the frozen statement hashes (`FROZEN_STATEMENTS_SHA256SUMS`), scans every Lean source for forbidden constructs (allowing exactly the eight open theorem bodies in `RegistryChallenge.lean`), builds `SpaceChargeLaw` and `RegistrySolution`, and confirms that every mapped declaration depends only on Lean's three standard axioms. It ends with:

       Audited 26 distinct declarations across 20 mapped rows (0 unmapped).
       PASS All mapped declarations use only permitted kernel axioms.
       PASS Build, source scan and mapped declaration audit.

3. To print Lean's axiom reports directly for the eight compared theorems, run `lake env lean PrintAxioms.lean`. To compare `RegistryChallenge.lean` against `RegistrySolution.lean` with `lake comparator`, run:

       lake comparator --config=comparator.json
       lake comparator --config=comparator.json --paranoid

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
