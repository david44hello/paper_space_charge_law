# The Child-Langmuir Law Caps Steady Cold Unipolar 3D Parallel-Plate Current in Any Static Magnetic Field

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/DMLWD.RVSFT  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25649278  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25639271

## Abstract

The classical Child–Langmuir law (1911–1913) caps the steady electron current density between infinite parallel plates of separation d and voltage V at J_CL = (4/9) ε₀ √(2e/m) V^{3/2}/d², assuming one-dimensional, cold, laminar, unmagnetized flow. Whether three-dimensional non-uniform or patchy emission, curved electrodes, multi-stream trajectory crossing, relativistic speeds, or arbitrary static magnetic fields can surpass this space-charge ceiling has remained open. Here we prove an exact, non-perturbative three-dimensional deficit law governing any cold-emission (E₀ = 0) steady unipolar kinetic (Vlasov–Poisson–Lorentz or steady relativistic Vlasov–Maxwell) beam in an arbitrary bounded connected Lipschitz diode Ω ⊂ ℝ³ under arbitrary external and self-consistent static magnetic fields B(x), without laminar-flow or infinite-field hypotheses. Pairing (3/2) √φ Δφ = Δ(φ^{3/2}) − (4/3)|∇(φ^{3/4})|² with an ε-regularized Sturm–Picone weight on the vacuum harmonic potential yields five exact theorems: (1) in any bounded insulated-sidewall parallel-plate or periodic-patch diode, the area-averaged current density never exceeds J_CL (settling the cold-emission finite-patch analogue of the Chernin–Li–Lau periodic-sheet conjecture at zero, finite, or infinite B), with rigidity; (2) a closed-form harmonic-equipotential coarea ceiling for curved three-dimensional diodes without re-entrant insulated sidewalls (finite even at sharp electrode tips and within 5.0% of Langmuir–Blodgett for aspect ratios ≤ 10), together with exact three-dimensional optimality of the 1923–1924 Langmuir–Blodgett radial currents for all concentric spheres, all converging coaxial cylinders, and diverging coaxial cylinders up to the singular Sturm conjugate point R_conj ≈ 333.38; (3) a modified-Bessel-(1/6) capacity bound for bounded-potential strictly axial finite patches, proving the explicit strip bound 1 + (2/j_{1/6,1}) d/W (≈ 1 + 0.753 d/W) and convex-patch perimeter-to-area scaling; (4) three-dimensional steady relativistic Vlasov–Maxwell ceilings valid under arbitrary self-magnetic pinching for all eV/(mc²) ∈ (0, ∞) (unconditionally in planar/periodic diodes; without re-entrant insulated sidewalls in curved diodes), bridging exact 4/9 and the ultra-relativistic Jory–Trivelpiece limit 2 ε₀ c V A / d² in planar/periodic diodes (numerically within 1.255× of exact one-dimensional Jory–Trivelpiece); and (5) an exact kinetic Hull cutoff and strictly decreasing ceiling M(b) < 1 (M(1⁻) ≈ 0.8516) for collisionless y-translation-invariant (∂_y φ = 0, B_self = 0, p_y = 0) planar crossed-field diodes, plus an unconditional three-dimensional planar injected-beam (E₀ = eV₀ > 0) Bursian–Jaffé ceiling (closed-form 1369/1440 prefactor; optimized family numerically within 7.0% of exact one-dimensional Jaffé without virtual-cathode hypotheses). The theorems are tested against 48 direct 2D3V kinetic particle-in-cell simulations, three-dimensional harmonic and adjoint solvers, exact Langmuir–Blodgett tables, and published LANL DARHT Axis-I and NASA NSTAR/NEXT device benchmarks (with metallic nanogap data marking the classical-to-quantum boundary).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_space_charge_law/tree/v2.01/lean

Lean 4 and nanoda 0.4.32 checked the proofs. The `lake comparator` check matched **eight conditional statements** for smooth, non-periodic settings. Two are the weighted inequalities of Proposition 1. The other six give the planar deficit and ceiling in Theorem 1 (including one direction of rigidity for a nonempty anode), the coarea ceiling in 2(a), the relativistic bounds for each `p ∈ [0, 1/2]` in 4, and the bounds for each admissible split and for a fixed balanced split in 5(b).

The proofs use Lean's three standard axioms. Gauss–Green and a mixed maximum principle are explicit theorem inputs. They are not proved here. The approximating weights in Proposition 1(2) have nonpositive outward normal derivative at the anode. The flow results assume Gauss's law, current conservation, an energy cap, coarea slicing and a vacuum gradient nonzero almost everywhere in volume and on almost every slice. Planar results also assume `h = z/d` and `C_vac = ε₀ A/d`. The injected-beam bounds require integration formulas on both sides of the split.

The scope excludes periodic cells, converse rigidity, weak boundary traces at sharp tips, the final radial bounds of 2(b), the infinite-slab result of 3, the current bounds of Corollary 1, and the optimization, limits and numerical comparisons in 4 and 5(b). See the [detailed scope and library results](lean/README.md).

The Lean proof code on `main` matches `v2.01`. Comments, documentation and checksums have changed. To verify the 25 files covered by the `v2.01` timestamp manifest, use the `lean/` directory from that tag.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_space_charge_law/

## Contents

- `paper/space_charge_law_v2.pdf`: the paper (v2, 31 pages).
- `paper/space_charge_law_v2.tex`: its LaTeX source.
- `paper/figures/fig1_geometry_3d.pdf, paper/figures/fig2_pic_patches_bessel.pdf, paper/figures/fig3_relativistic_darht.pdf, paper/figures/fig4_crossed_field_and_jaffe.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The earlier Lean files and documentation at [`ebf7890c`](https://github.com/david44hello/paper_space_charge_law/tree/ebf7890ccae6c11935e789c96644e6789bada7c0), including all proof code, retain the [Apache License, Version 2.0](LICENSE-APACHE).
- New Lean comments and documentation since that commit are copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_space_charge_law/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_space_charge_law/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 20:00:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981595** (`2026-12-25 20:18:58 UTC`)
- **`v2.01`** — [`timestamps/v2.01/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_space_charge_law/blob/main/timestamps/v2.01/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2.01/SHA256SUMS.txt`](https://github.com/david44hello/paper_space_charge_law/blob/main/timestamps/v2.01/SHA256SUMS.txt) (25 files: lean/) | RFC 3161 (DigiCert): `2026-12-26 23:02:45 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-26 23:02 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_space_charge_law/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_space_charge_law/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 07:45:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981662** (`2026-12-26 08:00:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
