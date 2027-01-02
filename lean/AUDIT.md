# Kernel axiom audit

Lean reported dependencies for 3 distinct declarations in 3 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `QuantumVDW.all_targets` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumVDW.zero_temp_drop` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumVDW.zero_temp_unconditional` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
