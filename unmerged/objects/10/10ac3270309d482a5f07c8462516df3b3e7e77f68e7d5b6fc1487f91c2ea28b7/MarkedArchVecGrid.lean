import Q484.HeightFull.MarkedArchVec
import Q484.HeightFull.GridOrbitVector

namespace Q484.HeightFull
open Filter Topology Q484.HeightComplex Q484.Height
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
set_option maxHeartbeats 1200000

theorem markedArchVecGrid (expV : ℂ × ℂ →+ G) (u : ℂ →+ H)
    (sectionV : H → G) (inc : ℂ →+ G) (ζ : ℂ → ℂ)
    (ch : ∀ a b, u a ≠ 0 → expV (a,b + ζ a) = sectionV (u a) + inc b)
    (L : ℂ →L[ℝ] ℂ) (period : ∀ a b, expV (a,b) = 0 → b = L a)
    (Z T : ℂ) (K D : Set ℂ) (hk : IsCompact K)
    (reg : ∀ p ∈ K, p ∉ D → ContinuousAt ζ p)
    (pole : ∀ p ∈ K, p ∈ D → ∃ g : ℂ → ℂ, ContinuousAt g p ∧
      ∀ᶠ z in 𝓝 p, z ≠ p → (z-p)*ζ z = g z)
    {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N r : ℕ), 0 < N → r ≤ N →
    ∀ z ∈ K, u z ≠ 0 → (∀ p ∈ D, δ / N ≤ ‖z - p‖) →
    ∀ v : ℂ, N • (sectionV (u z) + inc v) = r • expV (Z,T) → ‖v‖ ≤ C * N := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn L.continuous.continuousOn
  obtain ⟨A,ha,hA⟩ := chart_simple_poles K D hk ζ reg pole
  refine ⟨‖T - L Z‖ + |B| + A / δ, by positivity, ?_⟩
  intro N r hn hr z hzk hz sep v h
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0:ℝ) < N := by positivity
  have hζ := hA z hzk (δ / N) (by positivity) ((div_le_iff₀ hp).mpr (by simpa using hd1.trans h1)) sep
  calc
    _ ≤ _ := markedArchVec expV u sectionV inc ζ ch L period Z T hn hr hz h
    _ ≤ ‖T - L Z‖ + |B| + A / (δ / N) :=
      add_le_add (add_le_add le_rfl ((hB _ hzk).trans (le_abs_self _))) hζ
    _ ≤ _ := by
      rw [div_div_eq_mul_div,add_mul,div_mul_eq_mul_div]
      exact add_le_add (le_mul_of_one_le_right (by positivity) h1) le_rfl

#print axioms markedArchVecGrid
end Q484.HeightFull
