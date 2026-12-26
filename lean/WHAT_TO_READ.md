# What to read

The comments above the compared theorems summarize their parameter hypotheses; full structure hypotheses are in `SpaceChargeLaw/Defs/Basic.lean` and `RegistryChallenge.lean`. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

The comparison used version 1 of the paper. Version 2 (`10.5281/zenodo.25649278`) keeps the same mathematical text and numbering. The `paper_lines` column in [the claim map](CLAIM_MAP.tsv) points to [the version 2 source](../paper/space_charge_law_v2.tex).

This folder formalizes and proves in Lean 4.37.1 eight compared theorems (Proposition 1, Theorem 1, Theorem 2(a), Theorem 4, and Theorem 5(b)) together with supporting library results for *The Child–Langmuir Law Caps Steady Cold Unipolar 3D Parallel-Plate Current in Any Static Magnetic Field* by Dave Goel (version 1 `space_charge_law_v1.tex` sha256 `85d1021cc821029829e9b7ca8323b95d97ff9ed8774a33862fa81d3f166dcd74`, `space_charge_law_v1.pdf` sha256 `a292f751279a5c7e9a60975aef7c2adb6eabe20f538d62908bce9c5a65848900`; version 2 keeps identical mathematical text and numbering):

- **Proposition 1 (`SpaceChargeLaw.Paper.prop_1_master_weighted`, `SpaceChargeLaw.Paper.prop_1_master_power_law`, compared):** master 3D Sturm–Picone / Hardy–Child–Langmuir identity for smooth non-periodic potentials and Sturm–Picone test families (with no cathode normal-derivative sign assumption on `φ` or `W_ε`) and for the power-law family `p ∈ [0, 1)` (proved via a smooth adaptation of Appendix A.1 using `chiCut`, with zero pointwise normal-derivative sign hypotheses on `Γ₀` or `Γ₁`).
- **Theorem 1 (`SpaceChargeLaw.Paper.thm_1_planar_child_langmuir`, compared):** 3D planar Child–Langmuir deficit inequality, ceiling `I ≤ I_CL` for smooth non-periodic flows obeying Gauss's law, `∇·J = 0`, and the energy cap, and one-way rigidity (`I = I_CL ⟹` Child–Langmuir potential, current density, and ballistic velocity support a.e.).
- **Theorem 2(a) (`SpaceChargeLaw.Paper.thm_2a_curved_coarea`, compared):** arbitrary-3D coarea ceiling for smooth non-periodic diodes with `∇h` continuous on `cl Ω`, proving interval-integrability and strict positivity of `∫_0^1 (t^(-1/3) - 1)/M(t) dt` directly for `M(t) = peakVacGrad D H t` (measurability of `M` is proved separately in the library).
- **Theorem 4 (`SpaceChargeLaw.Paper.thm_4a_relativistic_curved`, `SpaceChargeLaw.Paper.thm_4b_relativistic_planar`, compared):** arbitrary-3D (proving interval-integrability and strict positivity of `∫_0^1 wp(p, t)/M(t) dt` directly for `M(t) = peakVacGrad D H t`) and non-periodic planar relativistic ceilings for smooth flows obeying Gauss's law, `∇·J = 0`, and the relativistic energy cap for `p ∈ [0, 1/2]`, yielding the endpoint inequalities `I ≤ I_CL` at `p = 1/2` and `< 2 ε₀ c V A / d²` at `p = 0` (no asymptotic limit or `c_p` supremum characterization is stated).
- **Theorem 5(b) (`SpaceChargeLaw.Paper.thm_5b_optimized_family`, `SpaceChargeLaw.Paper.thm_5b_universal_ceiling`, compared):** optimized two-sided and universal closed-form `1369/1440` (grounded drift `1369/160` at `V = 0`) 3D non-periodic planar Bursian–Jaffé ceilings assuming `SplitPlanarGreen` at the split height `z*` (`φ + V₀ ≥ 0` is proved in the library as `thm_5b_potential_nonneg`).
- **Library-only results (not compared in `RegistryChallenge.lean`):** Lemma 1 (`Kinetic.lean`, equipotential flux for a.e. `t ∈ (0, 1)`); smooth-cutoff adaptation of Appendix A.1 (`MasterIdentity.lean`); 1D linearized ODE analysis and a separate abstract Sturm–Picone ceiling for Theorem 2(b) (`CurvedLB.lean`, not joined into `I ≤ I_LB` for spheres/cylinders); conditional bounded-domain capacity bound, Bessel-`1/6` anode slope/small-`k` limit/zero-mode integral, partial-integral positivity for Appendix A.5 (`c_n` not defined), and for Corollary 1 abstract tail and Steiner mass-ratio inequalities, convex-patch covering, and for strips only the final lower-bound inequality without the convolution (`BesselPatch.lean`, without bounding current); and Theorem 5(a) Hull cutoff, magnetically insulated ceiling (under `hcanon` with `J·ν = 0` on side walls), monotonicity, and Euler Beta–Gamma value at `1` (`HullJaffe.lean`; the left-hand limit `M(1⁻)` is unformalized).

The solution proofs use only Lean's three permitted kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) and are conditional on the stated mathematical inputs. See [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the claim-by-claim mapping.

## Assumed inputs and what is not formalized

All flow proofs work with smooth, non-periodic fields (`φ, h ∈ C⁰(cl Ω) ∩ C²(Ω)` with `∇φ, ∇h` continuous on `cl Ω`, `J ∈ C¹(Ω) ∩ C⁰(cl Ω)`, `J·ν = 0` on `Γ_N`). The Vlasov, Maxwell, and magnetic-field equations are not stated in Lean; flows assume Gauss's law, `∇·J = 0`, and `energy_cap` directly. Standard textbook theorems and boundary properties are carried explicitly as typed fields of structures in `SpaceChargeLaw/Defs/Basic.lean`:
- `DiodeDomain.gauss_green` and `SplitPlanarGreen.gauss_green_L`/`R`: Gauss–Green divergence theorem on bounded and split-cylinder domains with finite restricted boundary measures (Evans–Gariepy Thm. 4.6, Grisvard Thm. 1.5.3.1).
- `DiodeDomain.weak_max_principle`: weak maximum principle for mixed Dirichlet–Neumann elliptic problems (standard elliptic maximum principle, e.g., Gilbarg–Trudinger Ch. 3 & Ch. 8).
- `VacuumPotential`: existence of harmonic `h`, `0 < h < 1`, `h = 0` on `Γ₀`, `h = 1` on `Γ₁`, `∂_n h = 0` on `Γ_N`, and `C_vac = ε₀ ∫_{Γ₁} ∂_n h dσ₁ > 0` (no pointwise normal-derivative sign on `Γ₀`/`Γ₁` is assumed).
- `CoareaSlicing`: Federer coarea formula along vacuum equipotentials (`supported_slice`, `coarea_eq`, `coarea_integrable_slice`, `coarea_ae_zero`) and `∇h ≠ 0` a.e. in volume and on a.e. slice (Evans–Gariepy Thm. 3.11, Federer Thm. 3.2.12).
- In library modules only: `LangmuirBlodgett1D` (1D radial Langmuir–Blodgett profile), `ModifiedBesselOneSixth` (NIST DLMF Eqs. 10.28.2, 10.30.1), `BesselOneSixthODE` (NIST DLMF Sec. 10.21), and `ConvexPatchData.steiner_area`.

Not formalized:
- Periodic slabs and `y`-periodic cells (Theorems 1, 4(b), 5(a), 5(b)).
- Flows with jumps of `J` or `n` inside `Ω`, or interior points where `n` is infinite (e.g., turning surfaces or a virtual cathode at `φ = -V₀` passing current).
- The converse direction of rigidity in Theorem 1.
- Sharp-tip or re-entrant electrodes with unbounded `|∇h|` and weak `H¹` Lipschitz trace proofs without continuous closure gradients (Appendix A.1).
- The final 3D current bounds `I ≤ I_LB` for spheres and cylinders and the endpoint `s₁ = s_conj` in Theorem 2(b).
- The unbounded-slab Bessel kernel `K_d` construction in Theorem 3 and current bounds in Corollary 1.
- The left-hand limit `M(1⁻)` in Theorem 5(a), the `ratio → 1` limits and `≤ 1.255` comparison in Theorem 4(b), and the `V₀ → 0⁺` limit `4/9` and `7.0%`/`6.96%` comparisons in Theorem 5(b).
- The three remarks (equality at vacuum, finite `B_z`, coaxial Hull cutoff).
- Numerical computations (`R_conj ≈ 333.3773` in Appendix A.2, Appendix A.3 2D3V particle simulations, Appendix A.4, numerical tables) and Section 4 discussion/open problems.

## Module layout (`SpaceChargeLaw/`)

- [SpaceChargeLaw/Defs/Basic.lean](SpaceChargeLaw/Defs/Basic.lean): the shared definitions (`partial3`, `grad3`, `laplacian3`, `div3`, `peakVacGrad`, etc.) and structures used in the compared statements and library proofs.
- [SpaceChargeLaw/Proofs/Kinetic.lean](SpaceChargeLaw/Proofs/Kinetic.lean): 3D differential calculus lemmas for `partial3`, `grad3`, `laplacian3`, and `div3`, and proof of Lemma 1 (non-relativistic and relativistic potential bounds, kinetic current bounds, and equipotential flux for a.e. `t ∈ (0, 1)`).
- [SpaceChargeLaw/Proofs/Relativistic.lean](SpaceChargeLaw/Proofs/Relativistic.lean): algebraic analysis of `relF`, `relPsiStar`, and `relCp` for Theorem 4 (`F(ψ) ≤ c_p(ψ_V) ψ^p` on `(0, ψ_V]`).
- [SpaceChargeLaw/Proofs/MasterIdentity.lean](SpaceChargeLaw/Proofs/MasterIdentity.lean): pointwise Hardy–Sturm–Picone divergence identity (`div3_master_field`), smooth `C²` concave cutoff adaptation of Appendix A.1 (`chiCut`, `vacuum_dirichlet_energy`, `cathode_layer_energy`, `anode_layer_energy`, `cathode_normal_sign_cutoff`, `master_reg_bound_delta_cutoff`), `δ ↓ 0` and `ε ↓ 0` limit passage via Fatou's lemma, and proof of Proposition 1(1)–(2).
- [SpaceChargeLaw/Proofs/Planar.lean](SpaceChargeLaw/Proofs/Planar.lean): planar coarea lower bound and proof of Theorem 1 (deficit inequality, `I ≤ I_CL`, and one-way rigidity including ballistic velocity support).
- [SpaceChargeLaw/Proofs/RelativisticMain.lean](SpaceChargeLaw/Proofs/RelativisticMain.lean): curved coarea lower bound, measurability and a.e. positivity of `peakVacGrad D H`, interval-integrability and positive integral of `wp p / peakVacGrad D H`, and proof of Theorem 4(a) and the per-`p` bounds of Theorem 4(b) (including both endpoint inequalities).
- [SpaceChargeLaw/Proofs/CurvedLB.lean](SpaceChargeLaw/Proofs/CurvedLB.lean): proof of Theorem 2(a) and 1D ODE / abstract ceiling components of Theorem 2(b).
- [SpaceChargeLaw/Proofs/BesselPatch.lean](SpaceChargeLaw/Proofs/BesselPatch.lean): modified-Bessel-`1/6` vertical mode, exact anode Wronskian slope, small-`k` limit, zero-mode integral, conditional bounded-domain capacity bound, proof from `BesselOneSixthODE` of Appendix A.5 through partial-integral positivity (including zero spacing `z_{k+1} - z_k > 3` for `k ≥ 1`), and abstract Corollary 1(i)–(ii) inequalities.
- [SpaceChargeLaw/Proofs/HullJaffe.lean](SpaceChargeLaw/Proofs/HullJaffe.lean): exact properties and Euler Beta–Gamma value at `1` of `hullCeiling` via Mathlib's `Complex.betaIntegral_eq_Gamma_mul_div`, Theorem 5(a) (under `hcanon` with non-periodic walls), and Theorem 5(b) (automatic `φ + V₀ ≥ 0`, exact rational values at `r = 27/37`, optimized two-sided ceiling, and universal `1369/1440` and `1369/160` ceilings).
- [SpaceChargeLaw/Paper/Statements.lean](SpaceChargeLaw/Paper/Statements.lean): all eight compared paper statements wired directly to the library proofs.

## Where Lean takes another route

- **Classical regularity vs. weak Sobolev traces:** instead of formalizing weak `H¹` boundary traces and Stampacchia truncations, the Lean proofs work on classical `C²(Ω)` potentials with `∇φ` continuous on `cl Ω` and `J ∈ C¹(Ω) ∩ C⁰(cl Ω)`, keeping the exact same Sturm–Picone divergence identity, smooth concave cutoff adaptation of Appendix A.1, `δ ↓ 0` and `ε ↓ 0` regularization limits (via Fatou's lemma from Mathlib), and Hardy–Child–Langmuir factorization. Slicing in the planar theorems also uses `CoareaSlicing`, and the half-cylinder split uses `SplitPlanarGreen.vol_split`.
- **Appendix A.5 (`BesselPatch.lean`):** proved through partial-integral positivity from Mathlib calculus and `BesselOneSixthODE`, establishing the zero-spacing lower bound `z_{k+1} - z_k > 3` for `k ≥ 1` and the strict monotonic decay `A_{m+1} < A_m` by direct Sturm comparison against `sin((π/3)(t - z_k))` and explicit integral comparison on each half-wave.
- **Theorem 5(a) Beta–Gamma value at `1` (`HullJaffe.lean`):** evaluated directly from Mathlib's `Complex.betaIntegral_eq_Gamma_mul_div` and `Real.Gamma_one_half_eq`.

## Comparing the statements and independent checkers

`RegistryChallenge.lean` reproduces all definitions referenced by the compared theorems from `SpaceChargeLaw/Defs/Basic.lean` and states the eight compared theorems with open proofs (`sorry`), importing Mathlib only. `RegistrySolution.lean` re-exports `SpaceChargeLaw`. `comparator.json` configures `lake comparator` to verify that `RegistrySolution` proves every theorem listed in `RegistryChallenge` with identical types and only Lean's three standard axioms.

- **Lean 4 kernel:** builds `SpaceChargeLaw` and `RegistrySolution` from scratch with `lake build`.
- **Comparator (`lake comparator` and `--paranoid`):** compares `RegistryChallenge` and `RegistrySolution` in an isolated sandbox and replays the export through additional paranoid checks (including Lean's `leanchecker-paranoid` and bundled kernels).
- **NanoDa (`nanoda 0.4.32`):** an independent external kernel checker verifying the exported declarations using only Lean's three standard axioms.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
