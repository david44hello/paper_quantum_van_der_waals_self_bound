module

public import QuantumVDW.ExactOutcomes

/-!
# Exact visible-wall measurement on a finite wave
## version 0.10 — 20261226. The scale depends only on the trial law and the wall radius. Every function of the visible set can then be measured at the stated cost.
-/

@[expose] public section
open Set MeasureTheory Filter Topology
noncomputable section
namespace QuantumVDW.Walls.Field
open Measurement Truncate Slice

variable {d n R j : ℕ} {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    {g : Gas d} {ψ : Sector g n} {D : Set (Pt d)} {F : (I → Fin 2) → Z}
    (M : Field d n I)

theorem exact_measurement (hp : g.normalized D ψ) (hf : Reads M.loc R j F) {E : ℝ}
    (hc : ∀ ε > 0, Localization.cost (channel F ε M.value) ψ ≤ E) :
    ∃ P : Realization g n D Z, M.Exact F ψ P ∧
      (P.weight.mean fun z => (P.state z).kinetic) ≤ ψ.kinetic + E := by
  choose L hw using fun k => M.multipliers F (noise_pos k)
  choose φ hval hkin using fun z =>
    measured_limit M hf z ψ (L := L) (fun k => hw k z)
  obtain ⟨P,hP,hk⟩ := M.exact_assemble F hp hval
  refine ⟨P,hP,?_⟩
  rw [hk]
  apply le_of_tendsto (tendsto_finsetSum Finset.univ fun z _ => hkin z)
  refine .of_forall fun k => ?_
  rw [Localization.sum_kinetic_eq_cost (hw k) (M.channel_sum F (noise_pos k))]
  exact add_le_add le_rfl (hc _ (noise_pos k))

def areaAt (hp : g.normalized D ψ) (R j : ℕ) :=
  area (M.law hp) (M.walls R) M.sites R j

def hiddenAt (hp : g.normalized D ψ) (R j : ℕ) :=
  (M.law hp).mean fun a => ((hiddenCells (M.walls R a) (M.sites a) R j).card:ℝ)

def Controlled (_hp : g.normalized D ψ) (R j : ℕ) (E : ℝ) : Prop :=
  ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (F : (I → Fin 2) → Z),
    Reads M.loc R j F → ∃ P : Realization g n D Z, M.Exact F ψ P ∧
    ∀ v : Pt d → ℝ, (∃ S, IsShortForce v S) → (P.weight.mean fun z => g.energy v (P.state z)) ≤
      g.energy v ψ + E

/-- Simultaneous bounds on hidden volume and the energy of the exact measurement.
The constant K depends on the scalar smooth transition. Its value is independent
of the number of sites, particles and possible partitions. -/
theorem scale_measurement : ∃ K ≥ 0, ∀ (d R : ℕ) (ε : ℝ), 0 < ε →
    ∃ q > 0, ∀ (n : ℕ) (I : Type) [Fintype I] [DecidableEq I]
      (M : Field d n I) (g : Gas d) (D : Set (Pt d)) (ψ : Sector g n) (hp : g.normalized D ψ)
      (B C τ : ℝ), 0 ≤ B → 0 ≤ C → 0 < τ →
      (∀ x, separated x → budget M.value B C x) →
      ∃ j : ℕ, M.hiddenAt hp R j ≤ ε * M.areaAt hp R 0 ∧
        M.Controlled hp R j (g.K * (B*C*K) * ((M.areaAt hp R (j+1) + τ) / q)) := by
  obtain ⟨K,hK,H⟩ := visible_cost
  refine ⟨K,hK,?_⟩
  intro d R ε he
  obtain ⟨q,hq,hs⟩ := select_scale d R he
  refine ⟨q,hq,?_⟩
  intro n I _ _ M g D ψ hp B C τ hB hC ht hb
  obtain ⟨j,hj,hh⟩ := hs (Record I) (M.law hp) (M.walls R) M.sites τ ht
  refine ⟨j,hh,?_⟩
  intro Z _ _ F hf
  have h1 : M.areaAt hp R j ≤ (M.areaAt hp R (j+1) + τ) / q :=
    (le_div_iff₀' hq).mpr hj
  have h2 (a : ℝ) (ha : 0 < a) := H d n R j I Z M F hf B C hB hC hb a ha g D ψ hp
  obtain ⟨P,hP,hkin⟩ := M.exact_measurement hp hf h2
  refine ⟨P,hP,?_⟩
  rintro v ⟨S,hv⟩
  rw [M.exact_energy F hP hp hv,Gas.energy]
  have hk := g.kinetic_pos
  have h3 := mul_le_mul_of_nonneg_left hkin hk.le
  change g.K * (P.weight.mean _) ≤ g.K * (ψ.kinetic + B*C*K*M.areaAt hp R j) at h3
  linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ g.K * (B*C*K))]

end QuantumVDW.Walls.Field
