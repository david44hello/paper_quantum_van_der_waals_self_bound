module

public import QuantumVDW.PackingCount

/-! # Packing estimates in thin strips around cuts -/

@[expose] public section
open Set
noncomputable section
namespace QuantumVDW.GridCut
open Packing

variable {d n t : ℕ} {γ h : ℝ}

lemma card_le_rectangle {x : Position d n} (hx : separated x) (t : Finset (Fin n)) (v : Pt d) {s : Pt d} (hs : ∀ k, 0 ≤ s k)
    (h : ∀ i ∈ t, ∀ k, v k ≤ x i k ∧ x i k ≤ v k + s k) : (t.card : ℝ) ≤
      ∏ k, (((d:ℝ)+1)*s k+2) := by
  let F : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun k => Finset.Icc ⌊((d : ℝ) + 1) * v k⌋ ⌊((d : ℝ) + 1) * (v k + s k)⌋
  have h1 : t.card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun i => cell (x i)) ?_ (cell_injective hx).injOn
    intro i hi
    simp only [F, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro k
    have hk := h i hi k
    exact ⟨Int.floor_le_floor (by have := hk.1; gcongr), Int.floor_le_floor (by have := hk.2; gcongr)⟩
  calc (t.card : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast h1
    _ = ∏ k, ((Finset.Icc ⌊((d : ℝ) + 1) * v k⌋ ⌊((d : ℝ) + 1) * (v k + s k)⌋).card : ℝ) := by
        simp only [F, Fintype.card_piFinset, Nat.cast_prod]
    _ ≤ ∏ k : Fin d, (((d : ℝ) + 1) * s k + 2) := by
        refine Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_
        have hsk := hs k
        rw [Int.card_Icc]
        have h2 : ⌊((d : ℝ) + 1) * v k⌋ ≤ ⌊((d : ℝ) + 1) * (v k + s k)⌋ :=
          Int.floor_le_floor (by gcongr; linarith)
        have h3 : ((⌊((d : ℝ) + 1) * (v k + s k)⌋ + 1 - ⌊((d : ℝ) + 1) * v k⌋).toNat : ℝ)
            = ((⌊((d : ℝ) + 1) * (v k + s k)⌋ + 1 - ⌊((d : ℝ) + 1) * v k⌋ : ℤ) : ℝ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (by linarith)]
        rw [h3]
        push_cast
        have h4 := Int.floor_le (((d : ℝ) + 1) * (v k + s k))
        have h5 := Int.lt_floor_add_one (((d : ℝ) + 1) * v k)
        nlinarith

def strip (x : Position d n) (j : Fin d) (b r : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => |x i j - b| ≤ r

def stripBound (d : ℕ) := (4*((d:ℝ)+1)+2) * ((d:ℝ)+3)^(d-1)

lemma stripBound_pos (d : ℕ) : 0 < stripBound d := by unfold stripBound; positivity

lemma card_strip {x : Position d n} (hx : separated x) {L : ℝ} (hL : 1 ≤ L)
    (hc : ∀ i, x i ∈ cube d L) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (j : Fin d) (b : ℝ) :
    ((strip x j b (2/γ)).card : ℝ) ≤ stripBound d * (L^(d-1) / γ) := by
  let v := fun k : Fin d => if k = j then b - 2/γ else 0
  let s := fun k : Fin d => if k = j then 4/γ else L
  have hl : 0 < L := one_pos.trans_le hL
  have hs : ∀ k, 0 ≤ s k := by intro k; unfold s; split_ifs <;> positivity
  have hr : ∀ i ∈ strip x j b (2/γ), ∀ k, v k ≤ x i k ∧ x i k ≤ v k + s k := by
    intro i hi k
    obtain ⟨h1,h2⟩ := abs_le.mp (Finset.mem_filter.mp hi).2
    obtain ⟨h3,h4⟩ := hc i k (mem_univ _)
    unfold v s
    by_cases he : k = j
    · subst k
      simp only [ite_true]
      have : 4/γ = 2/γ + 2/γ := by ring
      constructor <;> linarith
    · simp only [he,ite_false]
      exact ⟨h3.le, by linarith⟩
  refine (card_le_rectangle hx _ _ hs hr).trans ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hrest : (∏ k ∈ Finset.univ.erase j, (((d:ℝ)+1)*s k+2)) =
      (((d:ℝ)+1)*L+2)^(d-1) := by
    calc
      _ = ∏ _k ∈ Finset.univ.erase j, (((d:ℝ)+1)*L+2) := by
        exact Finset.prod_congr rfl fun k hk => by simp [s, (Finset.mem_erase.mp hk).1]
      _ = _ := by simp
  rw [hrest]
  have hfirst : ((d:ℝ)+1)*s j+2 ≤ (4*((d:ℝ)+1)+2) / γ := by
    simp only [s,ite_true]
    field_simp
    linarith
  have hlast : ((d:ℝ)+1)*L+2 ≤ ((d:ℝ)+3)*L := by linarith
  calc
    _ ≤ ((4*((d:ℝ)+1)+2) / γ) * (((d:ℝ)+3)*L)^(d-1) :=
      mul_le_mul hfirst (pow_le_pow_left₀ (by positivity) hlast _) (by positivity) (by positivity)
    _ = _ := by rw [stripBound, mul_pow]; ring

def boundary (t : ℕ) (h γ : ℝ) (x : Position d n) : Finset (Fin n) :=
  Finset.univ.biUnion fun q : Fin d × Fin t => strip x q.1 (q.2.val*h) (2/γ)

lemma mem_boundary {x : Position d n} {i : Fin n} (j : Fin d) (k : Fin t)
    (hnear : |x i j - k.val*h| ≤ 2/γ) : i ∈ boundary t h γ x :=
  Finset.mem_biUnion.mpr ⟨(j,k), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnear⟩⟩

theorem card_boundary {x : Position d n} (hx : separated x) (ht : 1 ≤ t)
    (hc : ∀ i, x i ∈ cube d (t*h)) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hh : γ⁻¹ ≤ h) :
    ((boundary t h γ x).card : ℝ) ≤ d * stripBound d * t^d * (h^(d-1) / γ) := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hh' : 1 ≤ h := (one_le_inv₀ hγ).mpr hγ1 |>.trans hh
  have hL : 1 ≤ (t:ℝ) * h := one_le_mul_of_one_le_of_one_le ht' hh'
  have hsum := Finset.card_biUnion_le (s := Finset.univ)
    (t := fun q : Fin d × Fin t => strip x q.1 (q.2.val*h) (2/γ))
  calc
    _ ≤ ∑ q : Fin d × Fin t, ((strip x q.1 (q.2.val*h) (2/γ)).card : ℝ) := by
      unfold boundary
      exact_mod_cast hsum
    _ ≤ ∑ _q : Fin d × Fin t, stripBound d * (((t:ℝ)*h)^(d-1)/γ) :=
      Finset.sum_le_sum fun q _ => card_strip hx hL hc hγ hγ1 _ _
    _ = _ := by
      cases d with
      | zero => simp
      | succ d =>
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul, Nat.add_sub_cancel, mul_pow, pow_succ]
        ring

end QuantumVDW.GridCut
