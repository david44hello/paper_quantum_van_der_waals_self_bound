module

public import QuantumVDW.UniformOffsets

/-!
# Mean counts of sites covered with or without a second site
## version 0.10 — 20261226. The joint and single-cover terms depend on the pair only through its displacement.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Glue
open Corridor Kac GridCut
variable {d t : ℕ} {Ω : Type} [Fintype Ω]

def sumSeed (w : Law Ω) (D : Ω → Finset (Site d)) (f : Ω → Site d → ℝ) :=
  w.mean (fun i => ∑ b ∈ D i, f i b)

def miss (w : Law Ω) (D : Ω → Finset (Site d)) (k : Site d) (f : Ω → Site d → ℝ) :=
  sumSeed w D fun i b => if b+k ∉ D i then f i b else 0

def holes (w : Law Ω) (D : Ω → Finset (Site d)) (k : Site d) :=
  miss w D k (fun _ _ => 1)

def linked (w : Law Ω) (D : Ω → Finset (Site d)) (k : Site d) (f : Ω → Site d → Site d → ℝ) :=
  sumSeed w D fun i b => if b+k ∈ D i then f i b (b+k) else 0

lemma holes_nonneg (w : Law Ω) (D : Ω → Finset (Site d)) (k : Site d) :
    0 ≤ holes w D k :=
  by
    unfold holes miss sumSeed
    exact w.nonnegative fun _ => Finset.sum_nonneg fun _ _ => by dsimp only; split <;> simp

lemma covers_add (D : Ω → Finset (Site d)) (b c : Cell d t) (p : Draw D t) :
    p ∈ cover D c ↔ index b - p.2.val + (index c - index b) ∈ D p.1 := by
  rw [show index b - p.2.val + (index c - index b) = index c - p.2.val by abel]
  rfl

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

lemma draw_diff (w : Law Ω) (D : Ω → Finset (Site d)) (b c : Cell d t)
    (f : Draw D t → ℝ) (G : Ω → Site d → ℝ)
    (hf : ∀ p, f p = G p.1 (index b - p.2.val)) :
    (∫ p in cover D b \ cover D c, f p ∂distribution w D t) =
      miss w D (index c - index b) G / size D t := by
  classical
  have he : cover D b \ cover D c = cover D b ∩ (cover D c)ᶜ := rfl
  rw [he,← setIntegral_indicator (Set.toFinite _).measurableSet]
  refine draw_cover w D b _ _ ?_
  intro p _
  simp only [indicator_apply,mem_compl_iff,covers_add D b c,hf]

lemma draw_joint (w : Law Ω) (D : Ω → Finset (Site d)) (b c : Cell d t)
    (f : Draw D t → ℝ) (G : Ω → Site d → Site d → ℝ)
    (hf : ∀ p, f p = G p.1 (index b - p.2.val) (index c - p.2.val)) :
    (∫ p in cover D b ∩ cover D c, f p ∂distribution w D t) =
      linked w D (index c - index b) G / size D t := by
  classical
  rw [← setIntegral_indicator (Set.toFinite _).measurableSet]
  refine draw_cover w D b _ _ ?_
  intro p _
  simp only [indicator_apply,covers_add D b c,hf]
  rw [show index b - p.2.val + (index c - index b) = index c - p.2.val by abel]

lemma prob_diff (w : Law Ω) (D : Ω → Finset (Site d)) (b c : Cell d t) :
    (distribution w D t).real (cover D b \ cover D c) =
      holes w D (index c - index b) / size D t := by
  have he := draw_diff w D b c (fun _ => 1) (fun _ _ => 1) (fun _ => rfl)
  simpa [setIntegral_const,holes] using he

lemma prob_union (w : Law Ω) (D : Ω → Finset (Site d)) (b c : Cell d t) :
    (distribution w D t).real (cover D b ∪ cover D c) =
      (mass w D + holes w D (index c - index b)) / size D t := by
  have he : cover D b ∪ cover D c = cover D c ∪ (cover D b \ cover D c) := by
    ext x
    simp only [mem_union,mem_sdiff]
    tauto
  have hd : Disjoint (cover D c) (cover D b \ cover D c) :=
    Set.disjoint_left.mpr fun _ hx hy => hy.2 hx
  rw [he,measureReal_union hd (Set.toFinite _).measurableSet,prob_cover,prob_diff,add_div]

end QuantumVDW.Glue
