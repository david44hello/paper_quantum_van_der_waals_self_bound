module

public import QuantumVDW.GridProof

/-!
# The effect of changing a single label on the visible components
## version 0.10 — 20261226. If inserting one ball changes visibility at a larger scale, some old component was visible at the smaller scale near the center of the ball.
-/

@[expose] public section
open Set
namespace QuantumVDW.Walls
variable {d R n m : ℕ} {A B Q : Set (Site d)} {b c x y u : Site d}

def Near (n : ℕ) (x y : Site d) := ∀ i, |x i - y i| ≤ n

lemma Near.refl (n : ℕ) (x : Site d) : Near n x x := fun i => by simp

lemma Near.symm (h : Near n x y) : Near n y x := by
  intro i
  rw [abs_sub_comm]
  exact h i

lemma Near.mono (h : Near n x y) (hn : n ≤ m) : Near m x y :=
  fun i => (h i).trans (by exact_mod_cast hn)

lemma Near.trans (h : Near n x y) (h' : Near m y b) : Near (n+m) x b := by
  intro i
  exact (abs_sub_le (x i) (y i) (b i)).trans (by exact_mod_cast add_le_add (h i) (h' i))

lemma near_neighbor (h : Nb x y) : Near 1 x y := by simpa [Near] using h.2

def visible (A : Set (Site d)) (n : ℕ) :=
  {b | ∃ x y, Conn A b x ∧ Conn A b y ∧ ¬Near n x y}

lemma visible_sub (A : Set (Site d)) (n : ℕ) : visible A n ⊆ A := by
  rintro b ⟨x,y,hx,-⟩
  exact hx.left

lemma visible_mono (h : A ⊆ B) (hm : n ≤ m) : visible A m ⊆ visible B n := by
  rintro b ⟨x,y,hx,hy,h⟩
  exact ⟨x,y,hx.mono ‹A ⊆ B›,hy.mono ‹A ⊆ B›,fun hn => h (hn.mono hm)⟩

lemma visible_conn (h : Conn A b c) (hb : b ∈ visible A n) : c ∈ visible A n := by
  obtain ⟨x,y,hx,hy,hn⟩ := hb
  exact ⟨x,y,h.symm.trans hx,h.symm.trans hy,hn⟩

lemma not_visible_near (hb : b ∉ visible A n) (hx : Conn A b x) (hy : Conn A b y) :
    Near n x y := Classical.byContradiction fun hn => hb ⟨x,y,hx,hy,hn⟩

lemma touches_insert (hb : b ∈ visible (A ∪ Q) n) (h0 : b ∉ visible A n) :
    ∃ q ∈ Q, Conn (A ∪ Q) b q := by
  by_contra! hn
  obtain ⟨x,y,hx,hy,he⟩ := hb
  have hs : ∀ z, Conn (A ∪ Q) b z → z ∈ A :=
    fun z hz => hz.right.resolve_right (fun hq => hn z hq hz)
  exact h0 ⟨x,y,hx.into hs,hy.into hs,he⟩

lemma from_insert (hQ : ∀ q ∈ Q, Near R u q) (hb : b ∈ Q) (h : Conn (A ∪ Q) b y) :
    y ∈ Q ∨ ∃ z, Near (R+1) u z ∧ Conn A z y := by
  refine h.ind (P := fun y => y ∈ Q ∨ ∃ z, Near (R+1) u z ∧ Conn A z y)
    (Or.inl hb) ?_
  intro a x _ hax hx ha
  rcases hx with hx|hx
  · right
    rcases ha with ha|⟨z,hz,he⟩
    · exact ⟨x,(hQ _ ha).trans (near_neighbor hax),Conn.refl hx⟩
    · exact ⟨z,hz,he.step hax hx⟩
  · exact Or.inl hx

lemma near_if_hidden (hQ : ∀ q ∈ Q, Near R u q)
    (h0 : ∀ z, Near (R+1) u z → z ∉ visible A n)
    (hb : b ∈ Q) (h : Conn (A ∪ Q) b y) : Near (R+1+n) u y := by
  rcases from_insert hQ hb h with h|⟨z,hz,he⟩
  · exact (hQ _ h).mono (by omega)
  · exact hz.trans (not_visible_near (h0 z hz) (Conn.refl he.left) he)

theorem pivot (hQ : ∀ q ∈ Q, Near R u q) (hm : 2*(R+1+n) ≤ m)
    (h : visible (A ∪ Q) m ≠ visible A m) :
    ∃ z ∈ visible A n, Near (R+1) u z := by
  by_contra! hn
  apply h
  refine Set.Subset.antisymm (fun b hb => ?_) (visible_mono subset_union_left le_rfl)
  by_contra h0
  obtain ⟨q,hq,hbq⟩ := touches_insert hb h0
  obtain ⟨x,y,hx,hy,he⟩ := hb
  have hu : ∀ z, Near (R+1) u z → z ∉ visible A n := fun z hz hv => hn z hv hz
  have hx' := near_if_hidden hQ hu hq (hbq.symm.trans hx)
  have hy' := near_if_hidden hQ hu hq (hbq.symm.trans hy)
  exact he ((hx'.symm.trans hy').mono (by omega))

def expand (R : ℕ) (Z : Set (Site d)) := {b | ∃ a ∈ Z, Near R a b}

lemma expand_insert (R : ℕ) (A : Set (Site d)) (b : Site d) :
    expand R (insert b A) = expand R A ∪ {x | Near R b x} := by
  ext x
  simp only [expand,mem_union,mem_insert_iff,mem_ofPred_eq]
  constructor
  · rintro ⟨a,rfl|ha,h⟩
    · exact Or.inr h
    · exact Or.inl ⟨a,ha,h⟩
  · rintro (⟨a,ha,h⟩|h)
    · exact ⟨a,Or.inr ha,h⟩
    · exact ⟨b,Or.inl rfl,h⟩

theorem label_pivot (hm : 2*(R+1+n) ≤ m)
    (h : visible (expand R (insert b A)) m ≠ visible (expand R A) m) :
    b ∈ expand (R+1) (visible (expand R A) n) := by
  rw [expand_insert] at h
  obtain ⟨z,hz,he⟩ := pivot (R := R) (u := b) (fun _ hx => hx) hm h
  exact ⟨z,hz,he.symm⟩

end QuantumVDW.Walls
