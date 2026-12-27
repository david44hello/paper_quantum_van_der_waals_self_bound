module

public import QuantumVDW.ThermalGrid

/-!
# Convergence of the pressure as the range grows
## version 0.10 — 20261226. The positive-temperature inputs are the reference and thermodynamic hypotheses and Fock entropy subadditivity.
-/

@[expose] public section
open Set Filter Topology
namespace QuantumVDW
variable {d : ℕ} {g : Gas d}

theorem pointwise_limit (lim : Published.ThermalLimit g) (ref : Published.ThermalReference g)
    (ssa : Published.FockEntropy g) : PointwiseLP g := by
  rcases g.temp_nonneg.eq_or_lt with h|h
  · exact ground_pointwise h.symm
  · exact pointwise_of_upper lim ref (Kac.upper_of_grid ref (Kac.thermal_grid lim ref ssa h))

theorem pressure_approximation (lim : Published.ThermalLimit g) (ref : Published.ThermalReference g)
    (ssa : Published.FockEntropy g) : LocalApproximation g.reference g.p :=
  local_approximation ref lim (pointwise_limit lim ref ssa)

end QuantumVDW
