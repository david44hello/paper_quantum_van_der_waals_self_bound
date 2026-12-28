# Bosons and Fermions with a Weak Attraction of Long but Finite Range Can Jump in Density and, at Temperature Zero, Hold Themselves Together

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/DLDCR.KKLTR  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25701117  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25657238  
**Hexagon Math:** https://hexagonmath.org/2612.09221

## Abstract

We prove that identical quantum particles, bosons or fermions, in R^d (d >= 2) with a hard core and a weak attractive pair force of long but finite range (in Kac scaling) have a first-order transition between a thin and a dense phase, at positive temperature and in the ground state. Lieb proved in 1966 that at positive temperature the theory of van der Waals and Maxwell is exact for such quantum particles in the infinite-range limit. We show that this jump persists at finite range, at every fixed temperature T >= 0: for almost every attraction strength where the limit theory has a jump, and for long enough finite range (and with one fixed range across most of any closed bounded interval of such strengths), the pressure has a kink in the chemical potential and the free energy is affine between two densities. In the ground state, if there is no other attraction between the particles, for almost every strength of the attraction that is large enough (and for two-dimensional hard-disk bosons, for almost every positive strength), if the range is long enough, the thin phase is empty and the particles form self-bound matter: the density jumps from zero to a positive value at pressure zero. Then the N-particle ground-state energy in R^d is a negative volume term proportional to N plus a surface term between two positive constants times N^((d−1)/d) for large N, and bound clusters exist of arbitrarily large size. Nothing is assumed about the structure of the phases. The proof compares an equilibrium state with states glued from pieces of independent copies of itself, locating the domains by a smooth randomized position test whose mean kinetic cost is at most a small constant times the mean volume of the domain walls.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_quantum_van_der_waals_self_bound/tree/main/lean

## Contents

- `paper/quantum_van_der_waals_self_bound_v3.pdf`: the paper (v3, 34 pages).
- `paper/quantum_van_der_waals_self_bound_v3.tex`: its LaTeX source.
- `paper/figures/fig1_quantum_phase_coverage.pdf, paper/figures/fig2_selfbound_and_droplet.pdf, paper/figures/fig3_quantum_measurement_gluing.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `licenses/`: required license texts for earlier or third-party material.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. All rights reserved.
- Earlier public files and adapted portions listed by path or revision in `NOTICE` retain their original Apache-2.0 terms (see `NOTICE` and `licenses/Apache-2.0.txt`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_quantum_van_der_waals_self_bound/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_quantum_van_der_waals_self_bound/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (298 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 09:15:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981820** (`2026-12-27 09:37:34 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_quantum_van_der_waals_self_bound/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_quantum_van_der_waals_self_bound/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 13:20:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981689** (`2026-12-26 13:32:07 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_quantum_van_der_waals_self_bound/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_quantum_van_der_waals_self_bound/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 10:00:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981823** (`2026-12-27 10:32:24 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_quantum_van_der_waals_self_bound/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_quantum_van_der_waals_self_bound/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 00:45:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981913** (`2026-12-28 01:01:53 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
