module

public import QuantumVDW.CoverageMean

/-!
# Sites inside and outside the translated seed
## version 0.10 — 20261226. The number of oriented exits is unchanged by reversing the displacement. Population on the internal pairs is obtained by subtracting the exits.
-/

@[expose] public section
open Set
noncomputable section
namespace QuantumVDW.Glue
variable {d : ℕ} {Ω : Type} [Fintype Ω] (w : Law Ω) (D : Ω → Finset (Site d))

def common (S : Finset (Site d)) (k : Site d) := S.filter (fun b => b+k ∈ S)

lemma linked_eq (k : Site d) (F : Ω → Site d → Site d → ℝ) :
    linked w D k F = w.mean fun i => ∑ b ∈ common (D i) k, F i b (b+k) := by
  simp only [linked,sumSeed,common,Finset.sum_filter]

lemma reverse (S : Finset (Site d)) (k : Site d) (f : Site d → ℝ) :
    ∑ b ∈ common S k, f (b+k) = ∑ b ∈ common S (-k), f b := by
  refine Finset.sum_bij' (fun b _ => b+k) (fun b _ => b-k) ?_ ?_
    (fun b _ => add_sub_cancel_right _ _) (fun b _ => sub_add_cancel _ _) (fun _ _ => rfl)
  · intro b hb
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨h2,by simpa using h1⟩
  · intro b hb
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨by simpa [sub_eq_add_neg] using h2,by simpa using h1⟩

lemma from_left (k : Site d) (f : Ω → Site d → ℝ) :
    (w.mean fun i => ∑ b ∈ common (D i) k, f i b) =
      sumSeed w D f - miss w D k f := by
  rw [eq_sub_iff_add_eq,miss,sumSeed,sumSeed,← Law.add]
  congr 1
  funext i
  simp only [common,Finset.sum_filter,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by by_cases hb : b+k ∈ D i <;> simp [hb]

lemma from_right (k : Site d) (f : Ω → Site d → ℝ) :
    (w.mean fun i => ∑ b ∈ common (D i) k, f i (b+k)) =
      sumSeed w D f - miss w D (-k) f := by
  simp_rw [reverse]
  exact from_left _ _ _ _

lemma common_card (k : Site d) :
    (w.mean fun i => ((common (D i) k).card:ℝ)) = mass w D - holes w D k := by
  simpa [mass,sumSeed,holes] using from_left w D k (fun _ _ => 1)

lemma holes_neg (k : Site d) : holes w D (-k) = holes w D k := by
  have he := from_right w D k (fun _ _ => 1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,common_card] at he
  have ht : sumSeed w D (fun _ _ => 1) = mass w D := by simp [sumSeed,mass]
  rw [ht] at he
  exact (sub_right_inj.mp he).symm

lemma slots (k : Site d) (f : Ω → Site d → ℝ) (hf : ∀ i b, 0 ≤ f i b) :
    (w.mean fun i => ∑ b ∈ common (D i) k, f i b) ≤ sumSeed w D f :=
  w.mono fun i => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun b _ _ => hf i b)

lemma lin_slots (k : Site d) (u : Ω → Site d → ℝ) (ρ : ℝ) :
    (w.mean fun i => ∑ b ∈ common (D i) k, (ρ * (u i b + u i (b+k)) - ρ^2)) =
      ρ * (2*sumSeed w D u - miss w D k u - miss w D (-k) u) -
      ρ^2 * (mass w D - holes w D k) := by
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,mul_comm _ (ρ^2)]
  rw [Law.sub,Law.mul,Law.add,Law.mul,common_card,from_left,from_right]
  ring

end QuantumVDW.Glue
