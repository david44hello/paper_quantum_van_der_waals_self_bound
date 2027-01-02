module

public import QuantumVDW.FiniteSurface
public import QuantumVDW.Spectral

/-!
# Strictly bound clusters beyond any fixed scaled mass
## version 0.10 — 20261226. This existence statement has no upper bound on cluster size and is weaker than the interval assertion of Theorem 1.4.
-/

@[expose] public section
open Filter Set Topology
noncomputable section
namespace QuantumVDW

lemma first_strict (E : ℕ → ℝ) {z c : ℝ} (hc : 0 < c)
    (hlim : Tendsto (fun n : ℕ => E n / n) atTop (𝓝 z)) :
    ∃ n : ℕ, 0 < n ∧ E n < (z+c) * n ∧ StrictSplit E n := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ E k < (z+c) * k := by
    obtain ⟨k,hk,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (hlim.eventually_lt_const (lt_add_of_pos_right z hc))).exists
    exact ⟨k,hk,(div_lt_iff₀ (by positivity)).mp he⟩
  let n := Nat.find hex
  obtain ⟨hn,he⟩ := Nat.find_spec hex
  have h (k : ℕ) (hk : 0 < k) (hlt : k < n) : (z+c) * k ≤ E k :=
    le_of_not_gt fun h => Nat.find_min hex hlt ⟨hk,h⟩
  refine ⟨n,hn,he,fun k hk hkn => ?_⟩
  have h1 := h k hk hkn
  have h2 := h (n-k) (by omega) (by omega)
  rw [Nat.cast_sub hkn.le] at h2
  change E n < (z+c)*n at he
  linarith

variable {d : ℕ} {g : Gas d} {α μ r : ℝ}

theorem large_strict_cluster (data : SelfBoundData g α μ r) (b : ℝ) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∃ n : ℕ, 1 < n ∧ b < γ^d * n ∧ StrictSplit (g.E α γ) n := by
  let B := max b 1
  have hB : 1 ≤ B := le_max_right _ _
  obtain ⟨c,hc,γ₁,hγ₁,h1⟩ := finite_mass_surface data (zero_lt_one.trans_le hB)
  refine ⟨min 1 γ₁,lt_min one_pos hγ₁, fun γ hγ hg => ?_⟩
  obtain ⟨z,-,hz,-⟩ := ground_threshold g data.temp α hγ
  obtain ⟨n,hn,he,hs⟩ := first_strict _ hc hz
  have hlarge : B < γ^d * n := by
    by_contra! hh
    linarith [(h1 γ hγ (le_min_iff.mp hg).2 z hz n hh).1]
  have hp : γ^d ≤ 1 := pow_le_one₀ hγ.le (le_min_iff.mp hg).1
  have hn' : (1:ℝ) < n := (hB.trans_lt hlarge).trans_le
    (mul_le_of_le_one_left (Nat.cast_nonneg _) hp)
  exact ⟨n,by exact_mod_cast hn', (le_max_left _ _).trans_lt hlarge,hs⟩

theorem growing_bound_clusters (data : SelfBoundData g α μ r)
    (rellich : Published.Rellich) (b : ℝ) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∃ n : ℕ, 1 < n ∧ b < γ^d * n ∧ StrictSplit (g.E α γ) n ∧
        g.boundCluster (g.potential α γ) n := by
  obtain ⟨γ₀,hγ₀,h⟩ := large_strict_cluster data b
  refine ⟨γ₀,hγ₀,fun γ hγ hg => ?_⟩
  obtain ⟨n,hn,hl,hs⟩ := h γ hγ hg
  exact ⟨n,hn,hl,hs,spectral_binding g α rellich γ hγ n hn hs⟩

end QuantumVDW
