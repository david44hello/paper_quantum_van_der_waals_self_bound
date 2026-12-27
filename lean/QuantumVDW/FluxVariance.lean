module

public import QuantumVDW.EdgeMoment

/-!
# The boundary term in the split and in the gluing comparison
## version 0.10 — 20261226. Subtracting the tangent correction leaves precisely the weighted mean squared deviation on the retained side.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Corridor
open Kac Slice Glue
variable {d n : ℕ} {Ω : Type} [Fintype Ω] {g : Gas d} {ψ : Ω → Sector g n}
    {U : Ω → Set (Pt d)}

lemma mean_flux (g : Gas d) (α γ h : ℝ) (D : Ω → Finset (Site d))
    (f : Ω → Site d → ℝ) (w : Law Ω) :
    (w.mean fun i => flux g α γ h (D i) (f i)) =
      ∑ k ∈ radiusSet d (reach γ h), linkFactor g α γ h k * miss w D k f := by
  unfold flux miss sumSeed
  simp only [Law.mean,Finset.mul_sum,expose]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

lemma flip_miss (g : Gas d) (α γ h : ℝ) (D : Ω → Finset (Site d))
    (f : Ω → Site d → ℝ) (w : Law Ω) (m : ℕ) :
    (∑ k ∈ radiusSet d m, linkFactor g α γ h k * miss w D (-k) f) =
      ∑ k ∈ radiusSet d m, linkFactor g α γ h k * miss w D k f := by
  refine Finset.sum_equiv (Equiv.neg (Site d)) ?_ ?_
  · intro i
    simp [mem_radius]
  · intro i _
    simp only [Equiv.neg_apply,factor_neg]

lemma miss_var (hp : ∀ i, g.normalized (U i) (ψ i)) (h ρ : ℝ) (D : Ω → Finset (Site d))
    (w : Law Ω) (k : Site d) :
    miss w D k (fun i => variance (ψ i) h ρ) =
      miss w D k (fun i => second (ψ i) h) -
      2*ρ*miss w D k (fun i => population (ψ i) h) + ρ^2 * holes w D k := by
  unfold holes miss sumSeed
  rw [← Law.mul,← Law.mul,← Law.sub,← Law.add]
  congr 1
  funext i
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b+k ∈ D i
  · simp [hb]
  · simpa [hb] using variance_eq (hp i) h ρ b

theorem flux_variance (hp : ∀ i, g.normalized (U i) (ψ i)) (α γ h r : ℝ)
    (D : Ω → Finset (Site d)) (w : Law Ω) :
    (w.mean fun i => flux g α γ h (D i) (second (ψ i) h)) / 2 =
      correction g α γ h r (reach γ h) ψ w D +
      (w.mean fun i => flux g α γ h (D i) (variance (ψ i) h (r*h^d))) / 2 := by
  rw [mean_flux,mean_flux,correction]
  let J := radiusSet d (reach γ h)
  let a := linkFactor g α γ h
  let u := fun i => population (ψ i) h
  let ρ := r*h^d
  have he := flip_miss g α γ h D u w (reach γ h)
  have hsum :
      (∑ k ∈ J, a k * miss w D k (fun i => second (ψ i) h)) +
      ρ * ∑ k ∈ J, a k * miss w D (-k) u =
      (∑ k ∈ J, repair w D u k (a k) ρ) +
      (∑ k ∈ J, a k * miss w D k (fun i => variance (ψ i) h ρ)) +
      ρ * ∑ k ∈ J, a k * miss w D k u := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [miss_var hp]
    unfold repair u
    ring
  change (∑ k ∈ J, a k * miss w D (-k) u) = ∑ k ∈ J, a k * miss w D k u at he
  rw [he] at hsum
  unfold J a ρ u at hsum
  linarith

end QuantumVDW.Corridor
