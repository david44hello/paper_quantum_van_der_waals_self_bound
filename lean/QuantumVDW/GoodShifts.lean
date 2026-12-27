module

public import QuantumVDW.KacRows

/-!
# A family of lattice shifts with positive attraction
## version 0.10 — 20261226. One continuity point with a positive value suffices for two adjacent cubes of lattice shifts.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Kac
open GridCut
variable {d m L : ℕ} {δ : ℝ}

/-- Parallel translates of a block of side m. -/
def stride (d m : ℕ) : Site d := fun _ => m

lemma stride_at (i : ℕ) (j : Fin d) : (i • stride d m) j = (i:ℤ) * m := by
  change i • (m:ℤ) = _
  exact nsmul_eq_mul _ _

def tile (base : Site d) (i : ℕ) (b : Cell d m) : Site d :=
  base + index b + i • stride d m

lemma tile_step (base : Site d) (i : ℕ) (b : Cell d m) :
    tile base (i+1) b = tile base i b + stride d m := by
  simp [tile,add_smul,add_assoc]

lemma tile_inj (base : Site d) (i : ℕ) :
    Function.Injective (tile (m := m) base i) :=
  fun _ _ h => index_injective (add_left_cancel (add_right_cancel h))

lemma tile_disjoint (hd : 0 < d) (base : Site d) :
    Function.Injective (fun p : Fin L × Cell d m => tile base p.1.val p.2) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ he
  change tile base i.val b = tile base j.val c at he
  let k : Fin d := ⟨0,hd⟩
  have heq := congrFun he k
  simp only [tile,Pi.add_apply,index,stride_at] at heq
  have eqn : (b k).val + i.val*m = (c k).val + j.val*m := by
    exact_mod_cast (show ((b k).val:ℤ) + (i.val:ℤ)*m = (c k).val + (j.val:ℤ)*m by linarith)
  have hij : i.val = j.val := by
    rcases lt_trichotomy i.val j.val with h|h|h
    · have hl := Nat.mul_le_mul_right m (show i.val+1 ≤ j.val from h)
      rw [Nat.succ_mul] at hl
      have := (b k).isLt
      omega
    · exact h
    · have hl := Nat.mul_le_mul_right m (show j.val+1 ≤ i.val from h)
      rw [Nat.succ_mul] at hl
      have := (c k).isLt
      omega
  have he' := Fin.ext hij
  subst j
  exact Prod.ext rfl (tile_inj base _ he)

lemma positive_patch (g : Gas d) : ∃ y : Pt d, ∃ r > 0, ∃ a > 0,
    ∀ z, dist z y < r → a ≤ g.J z := by
  have hex : ∃ y, ContinuousAt g.J y ∧ 0 < g.J y := by
    by_contra! hn
    have hz : g.J =ᵐ[volume] (fun _ => 0) := by
      filter_upwards [g.long.continuous_ae] with y hy
      exact le_antisymm (hn y hy) (g.long.nonneg y)
    have he := integral_congr_ae hz
    rw [g.unit_mass] at he
    simp at he
  obtain ⟨y,hy,hp⟩ := hex
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp hy (g.J y/2) (by positivity)
  refine ⟨y,r,hr,g.J y/2,by positivity,fun z hz => ?_⟩
  have h1 := h hz
  rw [Real.dist_eq,abs_lt] at h1
  linarith

lemma tile_close {r : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδr : δ ≤ r/8)
    (hm : (m:ℝ)*δ ≤ r/4) (y : Pt d) (i : ℕ) (hi : i ≤ 1) (b : Cell d m) :
    dist (fun j => δ * (tile (idx δ y) i b j : ℝ) : Pt d) y < r := by
  refine (dist_pi_lt_iff hr).mpr fun j => ?_
  have hx := ((mem_box hδ).mpr (rfl : idx δ y = idx δ y)) j (mem_univ _)
  have hb : (↑(b j).val : ℝ) < m := by exact_mod_cast (b j).isLt
  have hi' : (i:ℝ) ≤ 1 := by exact_mod_cast hi
  have he : δ * (i * (m:ℝ)) ≤ (m:ℝ)*δ := by
    rw [mul_comm δ, mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hi'
  rw [Real.dist_eq,abs_lt]
  simp only [tile,index,Pi.add_apply,stride_at]
  push_cast
  constructor <;> linarith [hx.1,hx.2,mul_lt_mul_of_pos_left hb hδ,
    show 0 ≤ δ * (↑(b j).val : ℝ) by positivity,show 0 ≤ δ * (i * (m:ℝ)) by positivity]

theorem good_shifts (g : Gas d) :
    ∃ a > 0, ∃ c > 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ m : ℕ, ∃ base : Site d,
      c ≤ δ^d * (m:ℝ)^d ∧ ∀ i : ℕ, i ≤ 1 → ∀ b : Cell d m,
        δ^d * a ≤ weight true g.J δ (tile base i b) := by
  obtain ⟨y,r,hr,a,ha,h⟩ := positive_patch g
  refine ⟨a,ha,(r/8)^d,by positivity,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (by positivity : (0:ℝ) < r/8)] with δ hδ
  have h0 := hδ.1
  let m := ⌊(r/4) / δ⌋₊
  have hm : (m:ℝ)*δ ≤ r/4 := (le_div_iff₀ h0).mp (Nat.floor_le (by positivity))
  have hm' : r/4 < (m+1)*δ := (div_lt_iff₀ h0).mp (Nat.lt_floor_add_one _)
  refine ⟨m,idx δ y,?_,fun i hi b => ?_⟩
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [hδ.2]) d
  · let k := tile (idx δ y) i b
    have hmem : (fun j => δ * (k j:ℝ)) ∈ band δ k := fun j => by simp [h0.le]
    have he := h _ (tile_close hr h0 hδ.2 hm y i hi b)
    exact mul_le_mul_of_nonneg_left (he.trans (edge_compare g.long hmem).2) (by positivity)

end QuantumVDW.Kac
