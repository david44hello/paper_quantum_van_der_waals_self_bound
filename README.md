# Bosons and Fermions with a Weak Attraction of Long but Finite Range Can Jump in Density and, at Temperature Zero, Hold Themselves Together

Dave Goel · [Version 3 of the paper](https://doi.org/10.5281/zenodo.25701117) ([All versions](https://doi.org/10.5281/zenodo.25657238))

This snapshot contains the minimal Lean 4.37.1 formalization of all four main theorems of the paper (Theorems 1.1, 1.2(a)–(b), 1.3, and 1.4). At zero temperature (`g.T = 0`), Theorems 1.1, 1.2(a)–(b), and 1.3 are proved unconditionally from Lean's three standard axioms with zero external hypotheses (`QuantumVDW.zero_temp_unconditional`), and Theorem 1.4 uses only local Rellich–Kondrachov compactness (`QuantumVDW.zero_temp_drop`). For arbitrary temperatures `0 ≤ g.T`, `QuantumVDW.all_targets` proves all four theorems from five explicit published hypotheses (the four thermal hypotheses are guarded by `0 < g.T → ...` and drop out at `g.T = 0`). The [proof overview](lean/README.md) gives the exact scope, explicit hypotheses, and verification commands.

Copyright (C) Dave Goel 2026–now. [CC-BY-NC-SA-4.0](LICENSE) (third-party and earlier adapted files retain their Apache-2.0 terms; see [NOTICE](NOTICE) and [licenses/Apache-2.0.txt](licenses/Apache-2.0.txt)).
