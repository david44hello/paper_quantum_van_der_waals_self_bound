module

public import QuantumVDW.OffsetEnergy
public import QuantumVDW.SeamBound

/-!
# Finite support of the translated interaction
## version 0.10 — 20261226. One lattice radius suffices for the exact interaction between two cells and the lower envelope of the attraction.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Glue
open Kac GridCut Corridor
variable {d n m : ℕ} {h γ α R : ℝ} {g : Gas d} {v : Pt d → ℝ}
  {Ω : Type} [Fintype Ω] {N : Ω → ℕ} {k : Site d}

lemma linkFactor_zero (g : Gas d) (α : ℝ) (hh : 0 < h) (hg : 0 < γ)
    (hm : 1 ≤ γ*h*m) (hk : k ∉ radiusSet d m) :
    linkFactor g α γ h k = 0 := by
  rw [mem_radius] at hk
  push Not at hk
  obtain ⟨j,hj⟩ := hk
  let y : Pt d := fun i => γ*h*((-k) i : ℝ)
  have hy : y ∈ band (γ*h) (-k) := fun i => by simp [y]; positivity
  have hz : g.J y = 0 := by
    refine g.long.support y fun he => ?_
    have hi : |y j| ≤ 1 := abs_le.mpr (he j (mem_univ _))
    simp only [y,Pi.neg_apply,Int.cast_neg,abs_mul,abs_neg,abs_of_pos (mul_pos hg hh)] at hi
    have hc : (m:ℝ) < |(k j:ℝ)| := by exact_mod_cast hj
    exact (hm.trans_lt (mul_lt_mul_of_pos_left hc (mul_pos hg hh))).not_ge hi
  have he := (edge_compare g.long hy).1
  rw [hz] at he
  rw [linkFactor, weight, le_antisymm he (edge_nonneg g.long (mul_pos hg hh) _ _)]
  ring

lemma links_zero (hv : IsShortForce v R) (hh : 0 < h) (hm : R+h ≤ h*m)
    (hk : k ∉ radiusSet d m) (b : Site d) (x : Position d n) :
    links v h b (b+k) x = 0 := by
  rw [mem_radius] at hk
  push Not at hk
  obtain ⟨l,hl⟩ := hk
  have hc : (m:ℝ) < |(k l:ℝ)| := by exact_mod_cast hl
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  obtain ⟨h1,h2⟩ := (mem_selected.mp hi) l (mem_univ _)
  have h3 := (mem_selected.mp hj) l (mem_univ _)
  simp only [Pi.add_apply,Int.cast_add,mem_Ico] at h3
  have hd : R ≤ eucl (x i - x j) := by
    refine le_trans ?_ (Packing.abs_le_eucl _ l)
    rw [Pi.sub_apply]
    rcases lt_abs.mp hc with h|h
    · linarith [mul_lt_mul_of_pos_left h hh,neg_le_abs (x i l-x j l),h3.1]
    · linarith [mul_lt_mul_of_pos_left h hh,le_abs_self (x i l-x j l),h3.2]
  simp only [pairValue,hv.range _ hd,neg_zero,ite_self]

lemma two_zero (hv : IsShortForce v R) (hh : 0 < h) (hm : R+h ≤ h*m)
    (hk : k ∉ radiusSet d m) (ψ : Sector g n) (b : Site d) :
    two ψ v h b (b+k) = 0 := by
  simp only [two,Slice.meanPotential,links_zero hv hh hm hk,zero_mul,integral_zero,Finset.sum_const_zero]

theorem pair_support (g : Gas d) (α : ℝ) (hg : 0 < γ) (hh : 0 < h) :
    ∃ m : ℕ, 1 ≤ m ∧ 1 ≤ γ*h*m ∧
      (∀ k ∉ radiusSet d m, ∀ n : ℕ, ∀ ψ : Sector g n, ∀ b,
        two ψ (g.potential α γ) h b (b+k) = 0) ∧
      ∀ (Ω : Type) [Fintype Ω] (N : Ω → ℕ)
      (ψ : ∀ i, Sector g (N i)) (w : Law Ω) (D : Ω → Finset (Site d)) (k : Site d),
      k ∉ radiusSet d m → averagePair g α γ h ψ w D k = 0 := by
  obtain ⟨R,hv⟩ := g.finite_potential α hg
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 (max (1/(γ*h)) ((R+h)/h)))
  obtain ⟨h0,h1,h2⟩ := show (1:ℝ) < m ∧ 1/(γ*h) < m ∧ (R+h)/h < m by
    simpa only [max_lt_iff] using hm
  have hm1 := (div_le_iff₀' (mul_pos hg hh)).mp h1.le
  have hm2 := (div_le_iff₀' hh).mp h2.le
  refine ⟨m,by exact_mod_cast h0.le,hm1,fun _ hk _ ψ b => two_zero hv hh hm2 hk ψ b,?_⟩
  intro Ω _ N ψ w D k hk
  have hz : linked w D k (fun i => two (ψ i) (g.potential α γ) h) = 0 := by
    simp only [linked,sumSeed,two_zero hv hh hm2 hk,ite_self,Finset.sum_const_zero,Law.constant]
  simp only [averagePair,meanPair,hz,linkFactor_zero g α hh hg hm1 hk,zero_mul,
    mul_zero,zero_add,zero_div]

end QuantumVDW.Glue
