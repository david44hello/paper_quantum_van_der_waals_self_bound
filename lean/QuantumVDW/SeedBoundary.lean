module

public import QuantumVDW.MeanBoundary
public import QuantumVDW.StripCells

/-!
# The inner boundary of a finite subset of the integer lattice
## version 0.10 — 20261226. Every nonempty coordinate line has a last point. The finite Loomis–Whitney theorem applies after restricting to the finite alphabet of coordinates used.
-/

@[expose] public section
open Set OAI.Falconer
noncomputable section
namespace QuantumVDW.Corridor
variable {d n : ℕ}

def raise (b : Site d) (i : Fin d) : Site d := Function.update b i (b i + 1)

lemma raise_close (b : Site d) (i j : Fin d) : |raise b i j - b j| ≤ 1 := by
  by_cases h : j = i <;> simp [raise,h]

lemma line_end (S : Finset (Site d)) {b : Site d} (hb : b ∈ S) (i : Fin d) :
    ∃ a ∈ boundaryCells S, ∀ j, j ≠ i → a j = b j := by
  classical
  let T := S.filter (fun a => ∀ j, j ≠ i → a j = b j)
  have ht : b ∈ T := Finset.mem_filter.mpr ⟨hb,fun _ _ => rfl⟩
  obtain ⟨a,ha,hm⟩ := Finset.exists_max_image T (fun a => a i) ⟨b,ht⟩
  obtain ⟨hc,hd⟩ := Finset.mem_filter.mp ha
  refine ⟨a,Finset.mem_filter.mpr ⟨hc,raise a i,?_,raise_close a i⟩,hd⟩
  intro h
  have he : raise a i ∈ T :=
    Finset.mem_filter.mpr ⟨h,fun j hj => by simp [raise,hj,hd j hj]⟩
  have := hm (raise a i) he
  simp [raise] at this

lemma inner_power (hn : 1 ≤ n) (S : Finset (Site (n+1))) :
    S.card ^ n ≤ (boundaryCells S).card ^ (n+1) := by
  classical
  let T := insert (0:ℤ) (S.biUnion fun b => Finset.univ.image b)
  let encode : ℤ → ↥T := fun k =>
    if h : k ∈ T then ⟨k,h⟩ else ⟨0, Finset.mem_insert_self _ _⟩
  let f := fun b : Site (n+1) => encode ∘ b
  have hf {b} (hb : b ∈ S) (i : Fin (n+1)) : (f b i).val = b i := by
    have he : b i ∈ T := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨b,hb,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
    simp [f,encode,he]
  have hi : Set.InjOn f S := by
    intro x hx y hy he
    funext i
    exact (hf hx i).symm.trans ((congrArg Subtype.val (congrFun he i)).trans (hf hy i))
  have ha (i : Fin (n+1)) : (S.image f).image (eraseFinCoordinate i) ⊆
      (boundaryCells S).image (fun b => eraseFinCoordinate i (f b)) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c,hc,he⟩ := line_end S hb i
    refine Finset.mem_image.mpr ⟨c,hc,?_⟩
    funext j
    exact congrArg encode (he _ (Fin.succAbove_ne i j))
  have hl := finite_loomis_whitney_card n hn (S.image f)
  rw [Finset.card_image_of_injOn hi] at hl
  refine hl.trans ?_
  calc _ ≤ ∏ _i : Fin (n+1), (boundaryCells S).card :=
          Finset.prod_le_prod fun i _ =>
            (Finset.card_le_card (ha i)).trans Finset.card_image_le
    _ = _ := by simp

theorem inner_boundary (hd : 2 ≤ d) (S : Finset (Site d)) :
    (S.card : ℝ) ^ Torus.power d ≤ (boundaryCells S).card := by
  cases d with
  | zero => omega
  | succ n =>
    have hp : (S.card : ℝ)^n ≤ ((boundaryCells S).card : ℝ)^(n+1) := by
      exact_mod_cast inner_power (by omega) S
    have he : Torus.power (n+1) = (n:ℝ) * (((n+1 : ℕ) : ℝ)⁻¹) := by
      rw [Torus.power,div_eq_mul_inv, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [he, Real.rpow_mul (Nat.cast_nonneg _),Real.rpow_natCast]
    refine le_of_pow_le_pow_left₀ (show n+1 ≠ 0 by omega) (by positivity) ?_
    rw [Real.rpow_inv_natCast_pow (by positivity) (by omega)]
    exact hp

end QuantumVDW.Corridor
