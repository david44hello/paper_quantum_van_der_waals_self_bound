module

public import QuantumVDW.Potentials
public import QuantumVDW.Surface

/-! # Reduction of the droplet bounds and cluster conclusion

We isolate the two volume estimates and the spectral argument from
the arithmetic of particle numbers.
-/

@[expose] public section

open Set Filter Topology
namespace QuantumVDW

variable {d : ℕ} {g : Gas d} {α : ℝ}

theorem one_particle (g : Gas d) (v : Pt d → ℝ) :
    g.bottom v 1 = g.bottom (fun _ => 0) 1 := by
  have eqn (ψ : Sector g 1) : g.energy v ψ = g.energy (fun _ => 0) ψ := by
    simp [Gas.energy, Wave.pair, interaction]
  simp only [Gas.bottom, eqn]

def SurfaceLower (g : Gas d) (α : ℝ) : Prop :=
  ∃ c > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ z : ℝ,
    Tendsto (fun n : ℕ => g.E α γ n / n) atTop (𝓝 z) →
    ∀ n : ℕ, 1 ≤ n → c * surfaceScale d γ n ≤ g.E α γ n - z * n

def GoodNumbers (g : Gas d) (α : ℝ) : Prop :=
  ∃ c > 0, ∃ C > 0, ∃ D > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ z : ℝ,
    Tendsto (fun n : ℕ => g.E α γ n / n) atTop (𝓝 z) →
    ∃ l > 0, l ≤ γ⁻¹ ∧
      ∀ j : ℕ, γ⁻¹ ≤ j * l → ∃ k : ℕ, c * (j * l)^d ≤ k ∧ (k : ℝ) ≤ C * (j * l)^d ∧
        g.E α γ k - z * k ≤ D * ((j * l)^(d-1) / γ)

def SpectralBinding (g : Gas d) (α : ℝ) : Prop :=
  ∀ γ > 0, ∀ n : ℕ, 1 < n → StrictSplit (g.E α γ) n → g.boundCluster (g.potential α γ) n

/-- Shift the energy by its value on single particles. All split comparisons
and all surface energies are unchanged, with a uniform cost in the linear bound. -/
theorem drop_of_estimates (bound : SelfBinding g)
    (sub : ∀ α > 0, ∀ γ > 0, Subadditive (g.E α γ))
    (lower : ∀ α μ r, SelfBoundData g α μ r → SurfaceLower g α)
    (upper : ∀ α μ r, SelfBoundData g α μ r → GoodNumbers g α)
    (spectrum : ∀ α μ r, SelfBoundData g α μ r → SpectralBinding g α) : Drop g := by
  intro α μ r data
  obtain ⟨c, hc, γ₁, hγ₁, hlow⟩ := lower α μ r data
  obtain ⟨a, ha, b, hb, D, hD, γ₂, hγ₂, hgood⟩ := upper α μ r data
  obtain ⟨γ₃, hγ₃, hbound⟩ := bound α μ r data 1 one_pos
  let e := g.bottom (fun _ => 0) 1
  have hA : 0 < 1 + |μ| + |e| := by positivity
  obtain ⟨C, hC, hsurf⟩ := Surface.volume_and_surface g.dim hA hc ha hb hD
  refine ⟨c, hc, C, hC, min (min γ₁ γ₂) (min γ₃ 1), by positivity, fun γ hγ h => ?_⟩
  simp only [le_min_iff] at h
  obtain ⟨z, hz, hz0, -, -, -, -, hlim⟩ := hbound γ hγ h.2.1
  obtain ⟨l, hl, hlγ, hj⟩ := hgood γ hγ h.1.2 z hlim
  have hsmall : |z-e| ≤ 1 + |μ| + |e| := by
    have h1 : |z| ≤ 1 + |μ| := by
      simpa using (abs_sub_le z μ 0).trans (add_le_add_left hz |μ - 0|)
    exact (abs_sub z e).trans (add_le_add_left h1 _)
  let f : ℕ → ℝ := fun n => g.E α γ n - e * n
  have hsub : Subadditive f := by
    intro m n
    simp only [f, Nat.cast_add, mul_add]
    linarith [sub α data.strength γ hγ m n]
  have heq (n : ℕ) : f n - (z-e) * n = g.E α γ n - z * n := by unfold f; ring
  have hf0 : f 0 = 0 := by
    obtain ⟨B, R, hV⟩ := Packing.finiteRange_potential g α hγ
    simp [f, Gas.E, bottom_zero hV g]
  have hf1 : f 1 ≤ 0 := by
    have : g.E α γ 1 = e := one_particle g _
    simp [f, this]
  obtain ⟨hest, hsplit⟩ := hsurf γ l (z-e) f hγ h.2.2 hl hlγ hsmall hsub hf0 hf1
    (fun n hn => by rw [heq]; exact hlow γ hγ h.1.1 z hlim n hn)
    (fun j hⱼ => by
      obtain ⟨k, hk, hk', hE⟩ := hj j hⱼ
      exact ⟨k, hk, hk', by rw [heq]; exact hE⟩)
  refine ⟨z, hz0, hlim, fun n hn => ?_, (fun N₀ hN₀ => ?_),
    spectrum α μ r data γ hγ⟩
  · rw [← heq]
    exact hest n hn
  · obtain ⟨n, hn, hN, hsplit'⟩ := hsplit N₀ hN₀
    have hn1 : 1 < n := by
      have : (1 : ℝ) < n := (Surface.one_le_threshold hγ h.2.2).trans_lt (hN₀.trans_lt hn)
      exact_mod_cast this
    have strict : StrictSplit (g.E α γ) n := by
      intro k hk hk'
      have he := hsplit' k hk hk'
      simp only [f, Nat.cast_sub hk'.le] at he
      linarith
    exact ⟨n, hn.le, hN, strict, spectrum α μ r data γ hγ n hn1 strict⟩

end QuantumVDW
