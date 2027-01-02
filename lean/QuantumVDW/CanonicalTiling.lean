module

public import QuantumVDW.Occupations
public import QuantumVDW.Copies

/-!
# Canonical trials in a tiled cube
## version 0.10 — 20261226. The independent copies use the short range as corridor width. The attraction is evaluated after assembly.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Kac
open GridCut Tiling

variable {d t n m N : ℕ} {g : Gas d} {L R γ α : ℝ} {v : Pt d → ℝ}

lemma fits_region (hR : 0 ≤ R) {b : Cell d t} {x : Pt d} (hx : x ∈ region L R b) :
    Fits (L+R) b x := by
  intro i
  have h : x i - (b i).val * (L+R) ∈ Ioo 0 L := hx i (mem_univ _)
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem tile_canonical (hL : 0 < L) (hv : IsShortForce v R)
    (w : Canonical g (cube d L) n) (μ : ℝ) (s : Finset (Cell d t)) :
    ∃ u : Canonical g (⋃ b ∈ s, region L R b) (s.card*n),
      u.payoff v μ = s.card * w.payoff v μ ∧
      ∀ i σ, ∀ᵐ x, (u.wave i).val σ x ≠ 0 → arrangement s n (L+R) x := by
  classical
  have hR := zero_le_one.trans hv.one_le
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,zero_mul]
    refine ⟨Canonical.pure (vacuum_unit g _), ?_, fun _ _ => ?_⟩
    · rw [Canonical.pure_payoff,vacuum_energy]
      simp
    · exact .of_forall fun _ _ => ⟨Fin.elim0, fun i => Fin.elim0 i, fun f => by simp⟩
  | insert b s hb ih =>
    obtain ⟨u,he,hu⟩ := ih
    have sep : Canonical.Apart (⋃ c ∈ s,region L R c) (region L R b) R := by
      intro x hx y hy
      obtain ⟨c,hc,hcx⟩ := mem_iUnion₂.mp hx
      exact tiles_apart hL hR (show c ≠ b from fun h => hb (h ▸ hc)) hcx hy
    let z := w.shift (offset L R b)
    have hsub : (⋃ c ∈ s,region L R c) ∪ region L R b ⊆ ⋃ c ∈ insert b s,region L R c := by
      rintro x (hx|hx)
      · obtain ⟨c,hc,hcx⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨c,Finset.mem_insert_of_mem hc,hcx⟩
      · exact mem_iUnion₂.mpr ⟨b,Finset.mem_insert_self _ _,hx⟩
    rw [Finset.card_insert_of_notMem hb,Nat.succ_mul]
    refine ⟨(u.product z hv.one_le sep).mono hsub, ?_,fun i σ => ?_⟩
    · change (u.product z hv.one_le sep).payoff v μ = _
      rw [Canonical.product_payoff u z hv sep,he]
      unfold z
      rw [Canonical.shift_payoff]
      push_cast
      ring
    · have hfit (j : z.Index) (τ) : ∀ᵐ y, (z.wave j).val τ y ≠ 0 → ∀ k, Fits (L+R) b (y k) := by
        filter_upwards [(z.unit j).2.1 τ] with y hy hne k
        exact fits_region hR ((hy hne).2 k)
      exact product_arrangement hb (hu i.1) (hfit i.2) σ

theorem filled_canonical (hL : 0 < L) (hv : IsShortForce v R)
    (w : Canonical g (cube d L) n) (μ : ℝ) (t : ℕ) :
    ∃ u : Canonical g (cube d (t*(L+R))) (t^d*n), u.payoff v μ = (t:ℝ)^d * w.payoff v μ ∧
      ∀ i σ, ∀ᵐ x, (u.wave i).val σ x ≠ 0 → filled t n (L+R) x := by
  have h := tile_canonical hL hv w μ (Finset.univ : Finset (Cell d t))
  rw [show (Finset.univ : Finset (Cell d t)).card = t^d by simp [Cell],Nat.cast_pow] at h
  obtain ⟨u,he,hu⟩ := h
  have hsub : (⋃ b ∈ (Finset.univ : Finset (Cell d t)), region L R b) ⊆
      cube d ((t:ℝ)*(L+R)) := iUnion₂_subset (fun b _ => inside hL (zero_le_one.trans hv.one_le) (le_refl ((t:ℝ)*(L+R))) b)
  refine ⟨u.mono hsub, he, fun i σ => ?_⟩
  filter_upwards [hu i σ] with x hx hne
  exact full (hx hne)

end QuantumVDW.Kac
