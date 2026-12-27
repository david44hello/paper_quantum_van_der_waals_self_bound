module

public import QuantumVDW.AveragedGlue
public import QuantumVDW.LinkEstimate

/-!
# Recovering the sharp energy of the seed
## version 0.10 — 20261226. Sum the translated pair terms over their full support. A correction is needed only for displacements with an exposed endpoint.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Glue
open Kac GridCut Corridor
variable {d m : ℕ} {Ω : Type} [Fintype Ω] {g : Gas d} {N : Ω → ℕ}
  {α γ h : ℝ}

lemma displacements (S : Finset (Site d)) (F : Site d → Site d → ℝ)
    (hz : ∀ k ∉ radiusSet d m, ∀ b, F b (b+k) = 0) :
    (∑ b ∈ S, ∑ c ∈ S, F b c) =
    ∑ k ∈ radiusSet d m, ∑ b ∈ S, if b+k ∈ S then F b (b+k) else 0 := by
  rw [Finset.sum_comm (s := radiusSet d m)]
  refine Finset.sum_congr rfl fun b _ => ?_
  let T := S.image (fun c => c-b)
  let f := fun k => if b+k ∈ S then F b (b+k) else 0
  have he : (∑ c ∈ S, F b c) = ∑ k ∈ T, f k := by
    rw [Finset.sum_image (fun _ _ _ _ h => sub_left_inj.mp h)]
    exact Finset.sum_congr rfl fun c hc => by simp [f,hc]
  rw [he]
  change _ = ∑ k ∈ radiusSet d m, f k
  have ht : ∀ k, k ∈ T ↔ b+k ∈ S := by
    intro k
    constructor
    · rintro h
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp h
      simpa using hc
    · exact fun hc => Finset.mem_image.mpr ⟨b+k,hc,add_sub_cancel_left b k⟩
  calc _ = ∑ k ∈ T ∩ radiusSet d m, f k := by
          symm
          refine Finset.sum_subset Finset.inter_subset_left fun k hk hn => ?_
          simp [f,hz k (fun he => hn (Finset.mem_inter.mpr ⟨hk,he⟩)) b]
    _ = _ := Finset.sum_subset Finset.inter_subset_right fun k hk hn =>
      ite_eq_right (fun h => hn (Finset.mem_inter.mpr ⟨(ht k).mpr h,hk⟩))

def seed (g : Gas d) (α γ h μ : ℝ) (ψ : ∀ i, Sector g (N i))
    (w : Law Ω) (D : Ω → Finset (Site d)) :=
  w.mean fun i => sharp g (g.potential α γ) μ (ψ i) (region h (D i))

lemma seed_eq (hg : 0 < γ) (hh : 0 < h) (μ : ℝ)
    {ψ : ∀ i, Sector g (N i)} {U : Ω → Set (Pt d)} (hp : ∀ i, g.normalized (U i) (ψ i))
    (w : Law Ω) (D : Ω → Finset (Site d))
    (hz : ∀ k ∉ radiusSet d m, ∀ n : ℕ, ∀ χ : Sector g n, ∀ b,
      two χ (g.potential α γ) h b (b+k) = 0) :
    seed g α γ h μ ψ w D = sumSeed w D (fun i => one g μ h (ψ i)) +
      (∑ k ∈ radiusSet d m, linked w D k (fun i => two (ψ i) (g.potential α γ) h)) / 2 := by
  obtain ⟨_,hv⟩ := g.finite_potential α hg
  have hc i : Core (ψ i) := fun σ => ((hp i).2.1 σ).mono fun _ hx hn => (hx hn).1
  have he (i) := displacements (D i) (two (ψ i) (g.potential α γ) h)
    (fun k hk => hz k hk _ _)
  unfold seed
  simp_rw [sharp_eq hh hv (hc _),he]
  rw [Law.add]
  congr 1
  unfold linked sumSeed Law.mean
  rw [Finset.sum_comm (s := radiusSet d m)]
  simp only [Finset.sum_div,mul_div_assoc,Finset.mul_sum]

def correction (g : Gas d) (α γ h r : ℝ) (m : ℕ) (ψ : ∀ i, Sector g (N i))
    (w : Law Ω) (D : Ω → Finset (Site d)) :=
  (∑ k ∈ radiusSet d m, repair w D (fun i => population (ψ i) h) k
    (linkFactor g α γ h k) (r*h^d)) / 2

end QuantumVDW.Glue
