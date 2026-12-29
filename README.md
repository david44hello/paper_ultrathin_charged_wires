# Ultrathin Charged Wires Break the Pressure-to-Electricity Efficiency Ceiling of Straight No-Slip Pores

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/TJGWC.JLRLD  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25736332  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25650710

## Abstract

Pressure that drives salt water through a charged pore also drives an electric current. What fraction of the pressure work can become electrical work? We study this question for nonlinear Poisson-Boltzmann equilibria and the steady linearized Poisson-Nernst-Planck-Stokes equations. There the maximum efficiency is an increasing function of a figure of merit β, and it tends to 100% as β → ∞. For counter-ions of valence z and diffusivity D in a liquid of permittivity ε and viscosity μ, let m = 2ε(k_B T/e)²/(μD). (1) For three-dimensional periodic or port-matched pores with no-slip walls and a bounded equilibrium potential, we bound β by an electrolyte constant times a weighted Stokes eigenvalue. The surface charge may vary in size and sign, and concentration polarization is kept in full. (2) Enclosed pores have universal ceilings. In a straight channel that contains only counter-ions, with axially uniform charge and finite conductance, β ≤ 4m/z² for every bounded simply connected cross-section and for every concentric annulus with two no-slip walls, whatever the size, the shape and the charge. Similar ceilings hold for symmetric salts of every concentration in simply connected cross-sections, and for three-dimensional pores in which the distance to the wall is superharmonic. (3) Without an outer no-slip wall, the efficiency can approach 100% at zero slip. For a charged wire of radius a in a cell of radius R with a stress-free outer boundary, every radial counter-ion state of finite charge obeys β ≤ (m/z²)(ln(R/a) + 4), and for an explicit family of charges β grows in proportion to ln(R/a). Logarithmic growth also holds on the two-dimensional periodic lattice of such wires, and for a charged sphere in a spherical cell with zero outer vorticity. (4) We extend the bounds to Navier slip and to ions of finite size. (5) For symmetric salts with an additional salt difference, the same eigenvalue bounds the combined electrical and osmotic output, the convective gain of the conductance matrix, and the electroviscous rise of the apparent viscosity. Numerical solutions in one, two and three dimensions are consistent with the bounds. On a computed square lattice of thin wires in aqueous lithium chloride the efficiency reaches about 30.6%, against 11.6% for the best planar slit. It remains open whether every enclosed three-dimensional pore has a ceiling, and whether the logarithmic growth holds on the three-dimensional cubic lattice.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_ultrathin_charged_wires/tree/main/lean

Partial proof for version 2 of the paper: Theorems 1–5 and Corollary 1.1 remain open in full. The Lean 4 (`v4.37.1`) library contains 13 mapped declarations (`4` direct, `9` conditional) using only Lean's three standard axioms, with no custom Lean axioms, no external computer checks, and no `native_decide`: 3 unconditional reduced one-dimensional radial declarations (Theorem 3(a1) first half of eq. (4.1), Theorem 3(a2) leading terms of eq. (4.2), and Theorem 3(a4) on supplied `C²` solutions) are verified against `RegistryChallenge.lean` with `lake comparator` and independently checked with `nanoda`; 1 additional uncompared unconditional reduced benchmark/sharpness declaration (Section 3) and 9 uncompared conditional declarations assume openly disclosed typed hypotheses covering PDE, conformal, and variational reductions and steps of the paper's own argument. See [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact statements, hypotheses, and verification instructions.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_ultrathin_charged_wires/

## Contents

- `paper/ultrathin_charged_wires_v2.pdf`: the paper (v2, 35 pages).
- `paper/ultrathin_charged_wires_v2.tex`: its LaTeX source.
- `paper/fig1_ceiling_and_escape.pdf, paper/fig2_enclosed_3d_and_onsager.pdf, paper/fig3_slip_and_steric.pdf, paper/fig4_3d_sphere_and_lattice.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_ultrathin_charged_wires/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_ultrathin_charged_wires/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 08:20:52 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981666** (`2026-12-26 08:38:55 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_ultrathin_charged_wires/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_ultrathin_charged_wires/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 03:06:41 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982101** (`2026-12-29 03:21:24 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_ultrathin_charged_wires/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_ultrathin_charged_wires/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (28 files: lean/) | RFC 3161 (DigiCert): `2026-12-29 01:30:12 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 01:30 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
