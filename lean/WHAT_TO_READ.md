# What to read

The comments above the compared theorems summarize their parameter hypotheses; full structure hypotheses are in `SpaceChargeLaw/Defs/Basic.lean` and `RegistryChallenge.lean`. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

Version 2 ([paper](https://doi.org/10.5281/zenodo.25649278)) keeps the mathematical text and numbering of version 1. The `paper_lines` column in [the claim map](CLAIM_MAP.tsv) points to [the version 2 source](https://github.com/david44hello/paper_space_charge_law/blob/ebf7890ccae6c11935e789c96644e6789bada7c0/paper/space_charge_law_v2.tex).

This guide maps the eight conditional statements compared in Lean 4.37.1 and the separate library results to *The Child–Langmuir Law Caps Steady Cold Unipolar 3D Parallel-Plate Current in Any Static Magnetic Field* by Dave Goel (version 1 `space_charge_law_v1.tex` sha256 `85d1021cc821029829e9b7ca8323b95d97ff9ed8774a33862fa81d3f166dcd74`, `space_charge_law_v1.pdf` sha256 `a292f751279a5c7e9a60975aef7c2adb6eabe20f538d62908bce9c5a65848900`).

- **Proposition 1.** Both inequalities concern smooth potentials and `V > 0`. For `prop_1_master_weighted` the anode normal derivative of `W_ε` is nonpositive. The approximants have integrable Laplacians and boundary fluxes, and `W_ε, η_ε, ∇η_ε` converge at every interior point. The right side uses the scalar limit `S.anodeFlux`. The outward normal derivatives of `φ` and `W_ε` have no prescribed sign at the cathode. For `prop_1_master_power_law` the vacuum potential and `ε₀ > 0` enter the bound for `0 ≤ p < 1`.
- **Theorem 1.** Under the planar and coarea hypotheses, `thm_1_planar_child_langmuir` gives the deficit inequality and `I ≤ I_CL`. With a nonempty anode, equality implies the potential profile throughout the interior and the current density and ballistic velocity support almost everywhere. Only this direction of rigidity is proved.
- **Theorem 2(a) (`SpaceChargeLaw.Paper.thm_2a_curved_coarea`, compared):** arbitrary-3D coarea ceiling for smooth non-periodic diodes with `∇h` continuous on `cl Ω`, proving interval-integrability and strict positivity of `∫_0^1 (t^(-1/3) - 1)/M(t) dt` directly for `M(t) = peakVacGrad D H t` (measurability of `M` is proved separately in the library).
- **Theorem 4.** The relativistic ceilings hold for each `p ∈ [0, 1/2]`. For `thm_4a_relativistic_curved` the integrand `wp(p,t)/M(t)` is interval-integrable and its integral is strictly positive. For `thm_4b_relativistic_planar` the endpoint bounds are `I ≤ I_CL` at `p = 1/2`, and `I ≤ 2 ε₀ c F(ψ_V) V A / d²` and `I < 2 ε₀ c V A / d²` at `p = 0`.
- **Theorem 5(b).** Both planar bounds use split data with a measurable interface of finite measure. The two-sided bound `thm_5b_optimized_family` holds for each `0 < z* < d` and `r_L, r_R > 0` satisfying `fB r_L / (z* / d) + fB r_R / (1 - z* / d) ≤ 0`. For `thm_5b_universal_ceiling` one split at `z* = d V₀^(3/4) / (V₀^(3/4) + (V + V₀)^(3/4))` suffices. Taking both shifts equal to `27/37` gives the coefficient `1369/1440` and the grounded bound `(1369/160) I_CL(V₀)` when `V = 0`. The potential may be negative under the finite-density and current conditions. The library proves `φ + V₀ ≥ 0` separately.
- **Additional library results.** These include Lemma 1, the smooth layer estimates of Appendix A.1, the one-dimensional radial analysis and a separate conditional bound in 2(b), bounded-domain capacity and Bessel results for 3 and Appendix A.5, and abstract strip and convex-patch inequalities for Corollary 1. In 5(a) the Hull cutoff and current bound require `hcanon` and zero side-wall current flux. The monotonicity and endpoint values of `hullCeiling` are separate scalar results. See [the library hypotheses](README.md#additional-results-proved-in-the-library-not-compared-in-registrychallengelean).

The solution uses Lean's three standard axioms. In [the claim map](CLAIM_MAP.tsv), `comparator = yes` marks the eight compared statements. Labels containing `OWN` flag assumptions to read alongside the paper's argument. The scope notes identify these inputs, including facts the paper explains or derives. The labels do not count missing proofs or custom axioms.

## Assumed inputs and what is not formalized

The six compared flow statements work with smooth, non-periodic fields (`φ, h ∈ C⁰(cl Ω) ∩ C²(Ω)` with `∇φ, ∇h` continuous on `cl Ω`, `J ∈ C¹(Ω) ∩ C⁰(cl Ω)`, `J·ν = 0` on `Γ_N`). The full Vlasov and Maxwell systems and the magnetic-field equations are not stated in Lean. Flows assume Gauss's law, `∇·J = 0`, and `energy_cap` directly. The records in [Basic.lean](SpaceChargeLaw/Defs/Basic.lean) specify mathematical inputs as well as regularity.
- `DiodeDomain.gauss_green` includes the side-wall flux. The half-cylinder formulas `SplitPlanarGreen.gauss_green_L` and `gauss_green_R` use test fields with zero normal flux on the side walls. These Gauss–Green formulas take finite restricted boundary measures (Evans–Gariepy Thm. 4.6, Grisvard Thm. 1.5.3.1).
- `DiodeDomain.weak_max_principle` assumes a maximum principle with Dirichlet data on the electrodes and zero normal derivative on the side walls. In Lemma 1, Steps 1 and 2, the paper tests with the negative part of the potential and the positive part of its difference from the scaled vacuum potential. Lean uses the stated mixed boundary principle for these deductions. Gilbarg and Trudinger, Chapters 3 and 8, give background on maximum principles.
- `VacuumPotential`: existence of harmonic `h`, `0 < h < 1`, `h = 0` on `Γ₀`, `h = 1` on `Γ₁`, `∂_n h = 0` on `Γ_N`, and `C_vac = ε₀ ∫_{Γ₁} ∂_n h dσ₁ > 0` (no pointwise normal-derivative sign on `Γ₀`/`Γ₁` is assumed).
- `CoareaSlicing` supplies the coarea formula along vacuum equipotentials (Evans–Gariepy Thm. 3.11, Federer Thm. 3.2.12), slice support, integrability and transfer of almost-everywhere vanishing. Separate fields require `∇h ≠ 0` almost everywhere in volume and almost everywhere on almost every slice. The paper uses analyticity and nonconstancy for the volume assertion and Sard's theorem for regular levels.
- `SturmPiconeFamily` specifies the sign of the outward normal derivative at the anode. The paper explains it using nonnegativity and the zero anode value of the approximating weight. `PlanarGeometry` supplies the formulas `h = z/d` on the closure and `C_vac = ε₀ A/d` for positive `A,d`. The paper obtains them from the geometry. All six compared flow statements take `CoareaSlicing`. The two injected-beam results also require the split volume formula, the plate areas and the plate normals.
- In library modules only: `LangmuirBlodgett1D` (1D radial Langmuir–Blodgett profile), `ModifiedBesselOneSixth` (NIST DLMF Eqs. 10.28.2, 10.30.1), `BesselOneSixthODE` (NIST DLMF Sec. 10.21), and `ConvexPatchData.steiner_area`.

Not formalized:
- Periodic slabs and `y`-periodic cells (Theorems 1, 4(b), 5(a), 5(b)).
- Flows with jumps of `J` or `n` inside `Ω`, or interior points where `n` is infinite (e.g., turning surfaces or a virtual cathode at `φ = -V₀` passing current).
- The converse direction of rigidity in Theorem 1.
- Sharp-tip or re-entrant electrodes with unbounded `|∇h|` and weak `H¹` Lipschitz trace proofs without continuous closure gradients (Appendix A.1).
- The final 3D current bounds `I ≤ I_LB` for spheres and cylinders and the endpoint `s₁ = s_conj` in Theorem 2(b).
- The unbounded-slab Bessel kernel `K_d` construction in Theorem 3 and current bounds in Corollary 1.
- The supremum characterization of `c_p`, minimization over `p` in 4(b) and optimization over admissible triples in 5(b).
- The left-hand limit `M(1⁻)` in Theorem 5(a), the `ratio → 1` limits and `≤ 1.255` comparison in Theorem 4(b), and the `V₀ → 0⁺` limit `4/9` and `7.0%`/`6.96%` comparisons in Theorem 5(b).
- The three remarks (equality at vacuum, finite `B_z`, coaxial Hull cutoff).
- Numerical computations (`R_conj ≈ 333.3773` in Appendix A.2, Appendix A.3 2D3V particle simulations, Appendix A.4, numerical tables) and Section 4 discussion/open problems.

## Module layout (`SpaceChargeLaw/`)

- [SpaceChargeLaw/Defs/Basic.lean](SpaceChargeLaw/Defs/Basic.lean): the shared definitions (`partial3`, `grad3`, `laplacian3`, `div3`, `peakVacGrad`, etc.) and structures used in the compared statements and library proofs.
- [SpaceChargeLaw/Proofs/Kinetic.lean](SpaceChargeLaw/Proofs/Kinetic.lean): 3D differential calculus lemmas for `partial3`, `grad3`, `laplacian3`, and `div3`, and proof of Lemma 1 (non-relativistic and relativistic potential bounds, kinetic current bounds, and equipotential flux for a.e. `t ∈ (0, 1)`).
- [SpaceChargeLaw/Proofs/Relativistic.lean](SpaceChargeLaw/Proofs/Relativistic.lean): algebraic analysis of `relF`, `relPsiStar`, and `relCp` for Theorem 4 (`F(ψ) ≤ c_p(ψ_V) ψ^p` on `(0, ψ_V]`).
- [SpaceChargeLaw/Proofs/MasterIdentity.lean](SpaceChargeLaw/Proofs/MasterIdentity.lean) proves the divergence identity and both Proposition 1 inequalities. Gauss–Green on `h ∇h` gives `vacuum_dirichlet_energy`. The smooth cutoff `chiCut` yields the two layer energy identities and the nonnegative weighted volume integral in `cathode_normal_sign_cutoff`. The power-law proof uses `master_reg_bound_delta_cutoff`. In the abstract weighted proof the cathode terms tend to zero with `δ^(1/2)` and `δ^(3/2)`.
- [SpaceChargeLaw/Proofs/Planar.lean](SpaceChargeLaw/Proofs/Planar.lean): planar coarea lower bound and proof of Theorem 1 (deficit inequality, `I ≤ I_CL`, and one-way rigidity for a nonempty anode including ballistic velocity support).
- [SpaceChargeLaw/Proofs/RelativisticMain.lean](SpaceChargeLaw/Proofs/RelativisticMain.lean): curved coarea lower bound, measurability and a.e. positivity of `peakVacGrad D H`, interval-integrability and positive integral of `wp p / peakVacGrad D H`, and proof of Theorem 4(a) and the per-`p` bounds of Theorem 4(b) (including both endpoint inequalities).
- [SpaceChargeLaw/Proofs/CurvedLB.lean](SpaceChargeLaw/Proofs/CurvedLB.lean): proof of Theorem 2(a) and 1D ODE / abstract ceiling components of Theorem 2(b).
- [SpaceChargeLaw/Proofs/BesselPatch.lean](SpaceChargeLaw/Proofs/BesselPatch.lean): vertical-mode expression defined from `ModifiedBesselOneSixth` data, anode slope derived from the assumed Wronskian for `d,k > 0`, small-`k` limit, zero-mode integral, conditional bounded-domain capacity bound with independent positive area parameter, proof from `BesselOneSixthODE` of Appendix A.5 through partial-integral positivity (using `app_a5_step_i` for zero spacing `z_{k+1} - z_k > 3` for `k ≥ 1`), and abstract Corollary 1(i)–(ii) inequalities.
- [SpaceChargeLaw/Proofs/HullJaffe.lean](SpaceChargeLaw/Proofs/HullJaffe.lean): exact properties and Euler Beta–Gamma value at `1` of `hullCeiling` via Mathlib's `Complex.betaIntegral_eq_Gamma_mul_div`, the flow deductions of Theorem 5(a) under `hcanon` with non-periodic walls, and Theorem 5(b) (automatic `φ + V₀ ≥ 0`, exact rational values at `r = 27/37`, two-sided bound for each admissible split, and universal `1369/1440` and `1369/160` ceilings).
- [SpaceChargeLaw/Paper/Statements.lean](SpaceChargeLaw/Paper/Statements.lean): all eight compared paper statements wired directly to the library proofs.

## Where Lean takes another route

- **Regularity and boundary terms.** The proofs use classical derivatives up to the required order and continuous closure gradients. Smooth cutoffs enter the power-law proof, while vanishing cathode terms suffice for the abstract weights. Fatou's lemma from Mathlib handles the regularization limits. Planar slicing uses `CoareaSlicing` and the two half-cylinders use `SplitPlanarGreen.vol_split`.
- **Appendix A.5 (`BesselPatch.lean`):** proved through partial-integral positivity from Mathlib calculus and `BesselOneSixthODE`, establishing the zero-spacing lower bound `z_{k+1} - z_k > 3` for `k ≥ 1` and the strict monotonic decay `A_{m+1} < A_m` by direct Sturm comparison against `sin((π/3)(t - z_k))` and explicit integral comparison on each half-wave.
- **Theorem 5(a) Beta–Gamma value at `1` (`HullJaffe.lean`):** evaluated directly from Mathlib's `Complex.betaIntegral_eq_Gamma_mul_div` and `Real.Gamma_one_half_eq`.

## Comparing the statements and independent checkers

`RegistryChallenge.lean` reproduces all definitions referenced by the compared theorems from `SpaceChargeLaw/Defs/Basic.lean` and states the eight compared theorems with open proofs (`sorry`), importing Mathlib only. `RegistrySolution.lean` re-exports `SpaceChargeLaw`. `comparator.json` configures `lake comparator` to verify that `RegistrySolution` proves every theorem listed in `RegistryChallenge` with identical types and only Lean's three standard axioms.

- **Lean 4 kernel:** builds `SpaceChargeLaw` and `RegistrySolution` from scratch with `lake build`.
- **Comparator** (`lake comparator`) compares the challenge and solution in an isolated sandbox. The `--paranoid` mode runs additional checks on the export.
- **NanoDa (`nanoda 0.4.32`):** an independent external kernel checker verifying the exported declarations using only Lean's three standard axioms.

Copyright (C) Dave Goel 2026–now. New material is licensed under [CC-BY-NC-SA-4.0](../LICENSE). Earlier material retains its Apache 2.0 terms as described in [NOTICE](../NOTICE).
