module

public import QuantumVDW.StripCells

/-!
# Strip cost is proportional to the number of boundary cells
## version 0.10 — 20261226. The dependence on the mesh width is the area of a single face.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Corridor
open GridCut Packing
variable {d n : ℕ} {R h : ℝ} {S : Finset (Site d)} {x : Position d n}

def facePrice (d : ℕ) (R : ℝ) :=
  (((d:ℝ)+1)*(2*(R+5))+2) * ((d:ℝ)+3)^(d-1)

def cellPrice (d : ℕ) (R : ℝ) := 2*d * facePrice d R

lemma face_packing (hR : 0 ≤ R) (hh : 1 ≤ h) (hx : separated x)
    (b : Site d) (j : Fin d) (high : Bool) :
    ((selected (slab h (R+5) b j high) x).card : ℝ) ≤ facePrice d R * h^(d-1) := by
  have hp := zero_lt_one.trans_le hh
  let v := fun i => if i = j then face h b j high - (R+5) else h*b i
  let s := fun i => if i = j then 2*(R+5) else h
  have hs : ∀ i, 0 ≤ s i := by intro i; unfold s; split_ifs <;> positivity
  have hloc : ∀ i ∈ selected (slab h (R+5) b j high) x, ∀ k,
      v k ≤ x i k ∧ x i k ≤ v k + s k := by
    intro i hi k
    obtain ⟨hb,ha⟩ := mem_selected.mp hi
    by_cases he : k = j
    · subst k
      simp only [v,s,ite_true]
      constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2]
    · simp only [v,s,he,ite_false]
      obtain ⟨h0,h1⟩ := hb k (mem_univ k)
      exact ⟨h0,h1.le⟩
  refine (card_le_rectangle hx _ _ hs hloc).trans ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hrest : (∏ i ∈ Finset.univ.erase j, (((d:ℝ)+1)*s i+2)) =
      (((d:ℝ)+1)*h+2)^(d-1) := by
    calc _ = ∏ _i ∈ Finset.univ.erase j, (((d:ℝ)+1)*h+2) :=
              Finset.prod_congr rfl fun i hi => by simp [s,(Finset.mem_erase.mp hi).1]
      _ = _ := by simp
  rw [hrest,facePrice,mul_assoc,← mul_pow,show s j = 2*(R+5) from ite_eq_left rfl]
  have he : ((d:ℝ)+1)*h+2 ≤ ((d:ℝ)+3)*h := by linarith
  gcongr

theorem strip_packing (hR : 0 ≤ R) (hh : R + 5 ≤ h) (hn : (region h S)ᶜ.Nonempty) :
    StripBound (region h S) R ((boundaryCells S).card * (cellPrice d R * h^(d-1))) := by
  intro n x hx
  have hp : 1 ≤ h := by linarith
  let T := (boundaryCells S) ×ˢ (Finset.univ : Finset (Fin d × Bool))
  let F := fun i : Site d × Fin d × Bool =>
    selected (slab h (R+5) i.1 i.2.1 i.2.2) x
  have hsub : selected (stripSet (region h S) R) x ⊆ T.biUnion F := by
    intro i hi
    obtain ⟨b,hb,j,high,hy⟩ :=
      strip_covered (zero_lt_one.trans_le hp) hh hn (mem_selected.mp hi)
    exact Finset.mem_biUnion.mpr ⟨(b,j,high), Finset.mem_product.mpr
      ⟨hb,Finset.mem_univ _⟩,mem_selected.mpr hy⟩
  calc _ ≤ ∑ i ∈ T, ((F i).card:ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ T, facePrice d R * h^(d-1) :=
          Finset.sum_le_sum fun i _ => face_packing hR hp hx i.1 i.2.1 i.2.2
    _ = _ := by
          rw [Finset.sum_const,nsmul_eq_mul]
          simp only [T,Finset.card_product,Finset.card_univ,Fintype.card_prod,
            Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,cellPrice]
          ring

end QuantumVDW.Corridor
