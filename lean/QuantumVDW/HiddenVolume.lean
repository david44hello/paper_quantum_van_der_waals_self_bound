module

public import QuantumVDW.PivotalWall
public import QuantumVDW.WallTail
public import QuantumVDW.Comparison

/-!
# Hidden volume at a chosen visibility scale
## version 0.10 — 20261226. A finite hidden component has an exterior neighbor. Charge the component to that neighbor at the preceding scale.
-/

@[expose] public section
open Set
noncomputable section
namespace QuantumVDW.Walls
variable {d R L n m j : ℕ} {A : Set (Site d)} {U : Finset (Site d)} {x y : Site d}

def scale (R : ℕ) := 4*(R+1)+4

lemma scale_one (R : ℕ) : 1 ≤ scale R := by unfold scale; omega

lemma scale_grows (R j : ℕ) : 2*(R+1+(scale R)^j) ≤ (scale R)^(j+1) := by
  rw [pow_succ]
  have ht : 1 ≤ (scale R)^j := Nat.one_le_pow j _ (scale_one R)
  unfold scale at *
  nlinarith

lemma visible_base (hd : 0 < d) (hR : 1 ≤ R) (A : Set (Site d)) :
    expand R A ⊆ visible (expand R A) 1 := by
  rintro b ⟨a,ha,hb⟩
  let i : Fin d := ⟨0,hd⟩
  let x := Function.update a i (a i - 1)
  let y := Function.update a i (a i + 1)
  have hc {z : Site d} (hz : Near R a z) : Conn (expand R A) a z := by
    refine conn_box' fun u hu => ⟨a,ha,fun j => ?_⟩
    obtain ⟨h1,h2⟩ := hu j
    have := abs_le.mp (hz j)
    rw [abs_le]
    omega
  have hx : Near 1 a x := by
    intro j
    by_cases hj : j = i
    · simp [x,hj]
    · simp [x,hj]
  have hy : Near 1 a y := by
    intro j
    by_cases hj : j = i
    · simp [y,hj]
    · simp [y,hj]
  refine ⟨x,y,(hc hb).symm.trans (hc (hx.mono hR)),(hc hb).symm.trans (hc (hy.mono hR)),?_⟩
  intro he
  have := he i
  simp only [x,y,Function.update_self,abs_le] at this
  omega

lemma small_exit (hd : 0 < d) (hx : x ∈ A) (hn : x ∉ visible A n) :
    ∃ u v, Conn A x u ∧ Nb u v ∧ v ∉ A := by
  have h : ∃ y, y ∉ A := by
    by_contra! h
    let i : Fin d := ⟨0,hd⟩
    let y := Function.update x i (x i + n + 1)
    have he : Conn A x y := conn_box' fun z _ => h z
    have hnear := not_visible_near hn (Conn.refl hx) he i
    simp only [y,Function.update_self,abs_le] at hnear
    omega
  obtain ⟨y,hy⟩ := h
  exact exists_exit hx hy

open Classical in
def active (A : Set (Site d)) (U : Finset (Site d)) (R n : ℕ) :=
  U.filter fun y => y ∈ expand (R+1) (visible A n)

def cube (y : Site d) (n : ℕ) :=
  Fintype.piFinset fun i => Finset.Icc (y i - n) (y i + n)

lemma mem_cube : x ∈ cube y n ↔ Near n y x := by
  simp only [cube,Fintype.mem_piFinset,Finset.mem_Icc,Near,abs_le]
  exact forall_congr' fun i => by omega

lemma card_cube (y : Site d) (n : ℕ) : (cube y n).card = (2*n+1)^d := by
  rw [cube,Fintype.card_piFinset]
  have he (i : Fin d) : (Finset.Icc (y i - n) (y i + n)).card = 2*n+1 := by
    rw [Int.card_Icc]
    omega
  simp [he]

def layer (A : Set (Site d)) (U : Finset (Site d)) (R i : ℕ) :=
  (active A U R (scale R ^ i)).biUnion (fun y => cube y (scale R ^ (i+1) + 1))

lemma charge_layer (hd : 0 < d) (hu : ∀ v ∉ A, v ∈ U) (hx : x ∈ visible A (scale R ^ j))
    (hn : x ∉ visible A (scale R ^ (j+1))) : x ∈ layer A U R j := by
  classical
  have ha := visible_sub _ _ hx
  obtain ⟨u,v,he,hb,hv⟩ := small_exit hd ha hn
  have hn' := not_visible_near hn (Conn.refl ha) he
  refine Finset.mem_biUnion.mpr ⟨v,Finset.mem_filter.mpr ⟨hu v hv,?_⟩,?_⟩
  · exact ⟨u,visible_conn he hx,(near_neighbor hb).mono (by omega)⟩
  · exact mem_cube.mpr (hn'.trans (near_neighbor hb)).symm

def buffer (A : Set (Site d)) (U : Finset (Site d)) (R j : ℕ) :=
  (Finset.range j).biUnion (layer A U R)

lemma hidden_in_buffer (hd : 0 < d) (hu : ∀ v ∉ A, v ∈ U) (h0 : A ⊆ visible A 1)
    (hx : x ∈ A) (hn : x ∉ visible A (scale R ^ j)) : x ∈ buffer A U R j := by
  induction j with
  | zero => exact (hn (by simpa using h0 hx)).elim
  | succ j ih =>
    by_cases h : x ∈ visible A (scale R ^ j)
    · exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (by omega),charge_layer hd hu h hn⟩
    · obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp (ih h)
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr
        ((Finset.mem_range.mp hi).trans (by omega)),hx⟩

lemma layer_size (A : Set (Site d)) (U : Finset (Site d)) (R i : ℕ) :
    (layer A U R i).card ≤ 5^d * (scale R ^ d)^(i+1) * (active A U R (scale R ^ i)).card := by
  refine Finset.card_biUnion_le.trans ?_
  simp only [card_cube,Finset.sum_const,smul_eq_mul]
  rw [mul_comm _ (active A U R (scale R ^ i)).card]
  refine Nat.mul_le_mul_left _ ?_
  rw [← pow_mul,mul_comm d (i+1),pow_mul,← mul_pow]
  have ht := Nat.one_le_pow (i+1) _ (scale_one R)
  exact Nat.pow_le_pow_left (by omega) _

lemma buffer_size (A : Set (Site d)) (U : Finset (Site d)) (R j : ℕ) :
    (buffer A U R j).card ≤ 5^d * ∑ i ∈ Finset.range j,
      (scale R ^ d)^(i+1) * (active A U R (scale R ^ i)).card := by
  rw [Finset.mul_sum]
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_assoc]
  exact layer_size _ _ _ _

end QuantumVDW.Walls
