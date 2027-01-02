module

public import QuantumVDW.ModeEnergy
public import QuantumVDW.ModeState
public import QuantumVDW.UpperGrid

/-!
# Local form costs of the labeled state
## version 0.10 — 20261226. Comparing sums over assignments avoids any regularity assumption on the spectrum of the original trial.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Kac
open GridCut Truncate Packing QuantumVDW.Localization

variable {d n t : ℕ} {g : Gas d} {h α γ B M D : ℝ}

def floorByCount (g : Gas d) (h α γ μ : ℝ) (m : ℕ) :=
  floorEnergy g h (adjusted g α γ h) μ m

def charge (g : Gas d) (a : Fin n → Cell d t) (ψ : Sector g n) (h α γ μ : ℝ) :=
  (∑ z, Modes.localEnergy g a z ψ) - (∑ z, floorByCount g h α γ μ (Modes.number a z)) * ψ.mass

lemma cost_bound (hv : FiniteRange g.φ B g.r) (hα : 0 ≤ α) (hg : 0 < γ) (h1 : γ*h ≤ 1)
    (hh : g.r ≤ h) (ht : 1 ≤ t) (μ : ℝ)
    {ψ : Sector g n} (hp : g.normalized (cube d (t*h)) ψ)
    {a : Fin n → Cell d t} (hw : Multiplier (mask h a) 1 D) :
    charge g a (mulSmooth ψ hw) h α γ μ ≤
      g.energy (g.potential α γ) (mulSmooth ψ hw) +
      ((t:ℝ)^d * rawUpper g α γ h μ + lost d t B g.r h - μ * n) * (mulSmooth ψ hw).mass := by
  obtain ⟨_,hu⟩ := g.finite_potential α hg
  let c := lost d t B g.r h + α * (total true g.J (γ*h) / (2*h^d) * ∑ b, count a b ^ 2)
  have hc (σ) : ∀ᵐ x, (mulSmooth ψ hw).val σ x ≠ 0 →
      Slice.sameBox g.φ a x - interaction (g.potential α γ) x ≤ c := by
    filter_upwards [hp.2.1 σ] with x hx hne
    obtain ⟨hs,hc⟩ := hx (right_ne_zero_of_mul hne)
    have hm : mask h a x ≠ 0 := by simpa using left_ne_zero_of_mul hne
    exact force_cut hv hh ht hα hg h1 hs hc (mask_fits hc hm)
  have he := Modes.sum_local_bound hu a (grouped_mask hp hw).1 hc
  have h0 := (zero_lt_one.trans_le g.short.one_le).trans_le hh
  have hf : (∑ z, floorByCount g h α γ μ (Modes.number a z)) =
      μ * n + α * (total true g.J (γ*h) / (2*h^d) * ∑ b, count a b ^ 2) -
        (t:ℝ)^d * rawUpper g α γ h μ := sum_floor g h0 a α γ μ
  rw [charge,hf]
  unfold c at he
  linarith

theorem cost_vector (hv : FiniteRange g.φ B g.r) (hα : 0 ≤ α) (hg : 0 < γ) (h1 : γ*h ≤ 1)
    (hh : g.r ≤ h) (ht : 1 ≤ t) (μ : ℝ)
    (hM : 0 ≤ M) (hm : ∀ i : Fin t, ∀ x, |deriv (window h i) x| ≤ M)
    {ψ : Sector g n} (hp : g.normalized (cube d (t*h)) ψ)
    (hw : ∀ a : Fin n → Cell d t, Multiplier (mask h a) 1 D) :
    (∑ a, charge g a (mulSmooth ψ (hw a)) h α γ μ) ≤
      g.energy (g.potential α γ) ψ - μ*n +
        (t*h)^d * (upperValue g α γ h μ + errorCoeff g B M / h) := by
  have hh1 := g.short.one_le.trans hh
  have hh0 := zero_lt_one.trans_le hh1
  have hsum := mask_sq (d := d) (n := n) ht hh1
  have hi := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    cost_bound hv hα hg h1 hh ht μ hp (hw a)
  obtain ⟨_,hu⟩ := g.finite_potential α hg
  obtain ⟨_,hF⟩ := hu.finiteRange
  have hint := pairIntegrable_of_finiteRange hF hu.measurable ψ
    (fun σ => (hp.2.1 σ).mono fun _ hx hne => (hx hne).1)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,sum_mass hw hsum ψ,hp.1,mul_one,
    sum_energy g _ hw hsum ψ hint] at hi
  have hr := zero_lt_one.trans_le g.short.one_le
  have hc := grid_kinetic hp ht (inv_pos.mpr hr) (inv_le_one_of_one_le₀ g.short.one_le)
    (by simpa using hh : (g.r⁻¹)⁻¹ ≤ h) hM hm
  have he : (t*h)^d * upperValue g α γ h μ = (t:ℝ)^d * rawUpper g α γ h μ := by
    rw [mul_pow,upperValue,rawUpper]
    field_simp
  rw [mul_add,he,← sum_cost g hh0]
  unfold lost sizeCost at hi
  unfold sizeCost at hc
  linarith [mul_le_mul_of_nonneg_left hc g.kinetic_pos.le]

end QuantumVDW.Kac
