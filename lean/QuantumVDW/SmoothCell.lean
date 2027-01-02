module

public import QuantumVDW.RawPayment

/-!
# A smooth proxy for the number of particles in a cell
## version 0.10 — 20261226. The one-particle probe vanishes off the cell and equals one except in a fixed-width strip. The error after dividing by volume is uniform in the trial.
-/

@[expose] public section
open Set MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace QuantumVDW.Walls
open Kac Corridor Truncate

variable {d n : ℕ} {h B : ℝ}

def probe (hB : ProfileBound B) (h : ℝ) (b : Site d) (x : Pt d) :=
  (mask hB (box h b) 0).u true x ^ 2

lemma probe_smooth (hB : ProfileBound B) (h : ℝ) (b : Site d) :
    ContDiff ℝ ∞ (probe hB h b) := ((mask hB (box h b) 0).smooth true).pow 2

lemma probe_range (hB : ProfileBound B) (h : ℝ) (b : Site d) (x : Pt d) :
    probe hB h b x ∈ Icc (0:ℝ) 1 := by
  let w := mask hB (box h b) 0
  have ht : w.u true x ^ 2 ≤ 1 := by
    rw [← w.squares x]
    exact Finset.single_le_sum (f := fun z => w.u z x^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  exact ⟨sq_nonneg _,ht⟩

lemma probe_out (hB : ProfileBound B) {b : Site d} {x : Pt d} (hx : x ∉ box h b) :
    probe hB h b x = 0 := by
  have hz : (mask hB (box h b) 0).u true x = 0 := by
    by_contra he
    exact hx (deep_sub _ le_rfl (mask_support hB _ _ _ he))
  rw [probe,hz]
  norm_num

lemma probe_core (hB : ProfileBound B) {b : Site d} {x : Pt d}
    (hx : x ∈ box h b) (hs : x ∉ stripSet (box h b) 0) :
    probe hB h b x = 1 := by
  have he : x ∈ deep (box h b) (0+4) := by
    by_contra hn
    exact hs ⟨hx,hn⟩
  change GridCut.rise (depth (box h b) 0 x) ^ 2 = 1
  rw [GridCut.rise_one _ (depth_big he).le,one_pow]

lemma probe_deriv (hB : ProfileBound B) (h : ℝ) (b : Site d) (x : Pt d) :
    fderiv ℝ (probe hB h b) x =
      (mask hB (box h b) 0).u true x • fderiv ℝ ((mask hB (box h b) 0).u true) x +
      (mask hB (box h b) 0).u true x • fderiv ℝ ((mask hB (box h b) 0).u true) x := by
  let w := mask hB (box h b) 0
  have hf := ((w.smooth true).differentiable (by simp) x).hasFDerivAt
  rw [show probe hB h b = fun y => w.u true y * w.u true y from funext fun _ => sq _]
  exact (hf.mul hf).fderiv

lemma probe_slope (hB : ProfileBound B) (h : ℝ) (b : Site d) (x : Pt d) :
    ‖fderiv ℝ (probe hB h b) x‖ ≤ 2*B := by
  let w := mask hB (box h b) 0
  have ha : |w.u true x| ≤ 1 := by
    have hc : w.u true x ^ 2 ≤ 1 := (probe_range hB h b x).2
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have hg : ‖w.u true x • fderiv ℝ (w.u true) x‖ ≤ B := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (w.grad _ _)
  rw [probe_deriv,two_mul]
  exact (norm_add_le _ _).trans (add_le_add hg hg)

lemma probe_flat (hB : ProfileBound B) {b : Site d} {x : Pt d} (hx : x ∉ box h b) :
    fderiv ℝ (probe hB h b) x = 0 := by
  rw [probe_deriv,mask_flat hB le_rfl true x (fun hn => hx hn.1)]
  simp

def sample (hB : ProfileBound B) (h : ℝ) (b : Site d) (x : Position d n) :=
  ∑ i, probe hB h b (x i)

lemma sample_eq (hB : ProfileBound B) (h : ℝ) (b : Site d) (x : Position d n) :
    sample hB h b x = ∑ i ∈ occupants h b x, probe hB h b (x i) := by
  symm
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => probe_out hB fun hx =>
    hi (mem_selected.mpr hx)

lemma sample_cap (hB : ProfileBound B) (h : ℝ) (b : Site d) (x : Position d n) :
    0 ≤ sample hB h b x ∧ sample hB h b x ≤ number h b x := by
  refine ⟨Finset.sum_nonneg fun _ _ => (probe_range _ _ _ _).1,?_⟩
  rw [sample_eq]
  calc _ ≤ ∑ _i ∈ occupants h b x, (1:ℝ) := Finset.sum_le_sum fun _ _ => (probe_range _ _ _ _).2
    _ = _ := by simp [number]

theorem sample_accuracy (hB : ProfileBound B) (hd : 2 ≤ d) (hh : 5 ≤ h)
    (b : Site d) {x : Position d n} (hx : separated x) :
    |sample hB h b x / h^d - number h b x / h^d| ≤ cellPrice d 0 / h := by
  have hp : 0 < h := by linarith
  let T := selected (stripSet (box h b) 0) x
  have hT : (T.card : ℝ) ≤ cellPrice d 0 * h^(d-1) :=
    single_strip hd le_rfl (by simpa using hh) b n x hx
  have he : number h b x - sample hB h b x ≤ T.card := by
    rw [sample_eq,number]
    have ht : ((occupants h b x).card:ℝ) = ∑ _i ∈ occupants h b x, (1:ℝ) := by simp
    rw [ht,← Finset.sum_sub_distrib]
    have hs : T ⊆ occupants h b x := fun i hi => mem_selected.mpr (mem_selected.mp hi).1
    rw [← Finset.sum_subset hs (f := fun i => 1 - probe hB h b (x i)) (fun i hi hn =>
      sub_eq_zero.mpr (probe_core hB (mem_selected.mp hi) (fun hh => hn (mem_selected.mpr hh))).symm)]
    calc _ ≤ ∑ _i ∈ T, (1:ℝ) := Finset.sum_le_sum fun _ _ =>
            sub_le_self _ (probe_range _ _ _ _).1
      _ = _ := by simp
  rw [abs_sub_comm,← sub_div,abs_of_nonneg (div_nonneg
    (sub_nonneg.mpr (sample_cap hB h b x).2) (by positivity))]
  refine (div_le_div_of_nonneg_right (he.trans hT) (by positivity : 0 ≤ h^d)).trans_eq ?_
  rw [show h^d = h^(d-1)*h by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]]
  field_simp

end QuantumVDW.Walls
