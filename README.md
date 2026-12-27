# Bosons and Fermions with a Weak Attraction of Long but Finite Range Can Jump in Density and, at Temperature Zero, Hold Themselves Together

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/DLDCR.KKLTR  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25681821  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25657238

## Abstract

We prove that identical quantum particles, bosons or fermions, with a hard core and a weak attractive pair force of long but finite range have a transition of first order between a thin and a dense phase, at positive temperature and in the ground state, in two or more dimensions. Lieb proved in 1966 that the theory of van der Waals and Maxwell is exact for quantum particles in the limit of infinite range. We show that the transition is there at finite range: the pressure as a function of the chemical potential has a kink, and the free energy is exactly affine between two densities. This holds for almost every strength of the attraction for which the limit theory has a jump, if the range is long enough, depending on the strength. In the ground state more is true if there is no other attraction between the particles, for almost every strength of the attraction that is large enough. Then the thin phase is empty, and the particles form self-bound matter: they hold together without a container, and at pressure zero the density jumps from zero to a positive value. The lowest energy of N particles in the whole space is a negative volume term proportional to N plus a surface term that lies, for large N, between two positive constants times N^((d−1)/d), as in the drop model of nuclei, and there are bound clusters of arbitrarily large size. For bosons that are hard disks all these statements on the ground state hold for almost every strength of the attraction, however small, if the range is long enough. Nothing is assumed about the structure of the phases. They may be superfluid, normal or crystalline. The proof compares an equilibrium state with states that are glued together from pieces of independent copies of itself. The new step is a way to find the domains of a quantum state from the positions of the particles at a mean cost of kinetic energy that is at most a small constant times the mean volume of the walls between the domains.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_quantum_van_der_waals_self_bound/tree/main/lean

## Contents

- `paper/quantum_van_der_waals_self_bound_v2.pdf`: the paper (v2, 30 pages).
- `paper/quantum_van_der_waals_self_bound_v2.tex`: its LaTeX source.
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

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
