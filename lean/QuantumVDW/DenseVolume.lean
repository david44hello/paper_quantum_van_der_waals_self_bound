module

public import QuantumVDW.DenseMass

/-!
# Volume of dense cells in the assignment law
## version 0.10 — 20261226. Packing controls each occupied outcome. The lower bound is a mean and the upper bound holds separately for every outcome.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Wide
open GridCut Kac
variable {d n t : ℕ} {g : Gas d} {r ε η h : ℝ}

def dense (g : Gas d) (r ε h : ℝ) (a : Fin n → Cell d t) :=
  Finset.univ.filter fun b => r-ε < count a b / vol g h

lemma two_counts (g : Gas d) (r ε h : ℝ) (a : Fin n → Cell d t) :
    (∑ b ∈ dense g r ε h a, count a b) + thinMass g r ε h a = n := by
  rw [dense,Finset.sum_filter,thinMass,← Finset.sum_add_distrib,← count_sum a]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : r-ε < count a b / vol g h
  · simp [h,h.not_ge]
  · simp [h,le_of_not_gt h]

lemma volume_upper (g : Gas d) (r ε : ℝ) (hh : 0 < h) (a : Fin n → Cell d t) :
    (r-ε) * (vol g h * (dense g r ε h a).card) ≤ n := by
  have hl : 0 ≤ thinMass g r ε h a := by
    refine Finset.sum_nonneg fun b _ => ?_
    split
    · exact count_nonneg _ _
    · exact le_rfl
  rw [← two_counts g r ε h a]
  refine le_add_of_le_of_nonneg ?_ hl
  calc _ = ∑ _b ∈ dense g r ε h a, (r-ε)*vol g h := by
              rw [Finset.sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum fun b hb =>
      ((lt_div_iff₀ (vol_pos g hh)).mp (Finset.mem_filter.mp hb).2).le

lemma cap_observed {ψ : Sector g n} (hp : g.normalized (cube d (t*(h*h))) ψ)
    (hh : 0 < h) (a : Fin n → Cell d t) (hn : observed ψ a h ≠ 0) (b : Cell d t) :
    count a b ≤ closePacking d * vol g h := by
  by_contra hc
  apply hn
  refine Finset.sum_eq_zero fun σ _ => integral_eq_zero_of_ae ?_
  filter_upwards [hp.2.1 σ] with x hx
  by_cases hv : ψ.val σ x = 0
  · simp [hv]
  by_cases ha : cut h h a x = 0
  · simp [ha]
  exact (hc (capacity (hx hv).1 hh (positions hh (hx hv).2 ha) b g)).elim

theorem volume_lower {ψ : Sector g n} (hp : g.normalized (cube d (t*(h*h))) ψ)
    (hh : 0 < h) (w : Law (Fin n → Cell d t)) (hw : ∀ a, w.weight a = observed ψ a h)
    (hm : w.mean (thinMass g r ε h) ≤ η * n) :
    (1-η) * n ≤ closePacking d * vol g h *
      w.mean (fun a => ((dense g r ε h a).card:ℝ)) := by
  let f := fun a : Fin n → Cell d t => ∑ b ∈ dense g r ε h a, count a b
  have hs : w.mean f + w.mean (thinMass g r ε h) = n := by
    rw [← Law.add]
    simp only [f,two_counts,Law.constant]
  refine le_trans (show (1-η)*n ≤ w.mean f by linarith) ?_
  rw [← Law.mul]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hz : w.weight a = 0
  · simp only [hz,zero_mul,le_refl]
  refine mul_le_mul_of_nonneg_left ?_ (w.nonneg a)
  rw [hw] at hz
  calc f a ≤ ∑ _b ∈ dense g r ε h a, closePacking d * vol g h :=
          Finset.sum_le_sum fun b _ => cap_observed hp hh a hz b
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

end QuantumVDW.Wide
