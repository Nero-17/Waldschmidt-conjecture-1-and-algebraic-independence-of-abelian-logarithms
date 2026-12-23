import Q484.Perimeter.ScalarTheorem
namespace Q484.Perimeter.Scalar
open Q484.Spectral (cartesianLength)
theorem u30_marginal_all_points {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
    {Δ : Set (ℝ × ℝ) → ℝ} (G : WholePlane 𝕜 Δ) (diag : G.diagonals)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b)
    {s : Set (ℝ × ℝ)} {a b : ℝ × ℝ} (hs : s.Finite)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (x : ℝ × ℝ) :
    Δ (insert x s) - Δ s ≤ Δ {a,b,x} - cartesianLength a b := by
  by_cases hx : x ∈ s
  · rw [Set.insert_eq_of_mem hx, sub_self, sub_nonneg, ← pair]
    apply price_mono G diag pos (by simp) (Set.insert_nonempty _ _)
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
    tauto
  · exact twoReaderLimit (C := 7) (by norm_num)
      (reader_compare G diag pos pair hs ha hb hab hx)
#print axioms u30_marginal_all_points
end Q484.Perimeter.Scalar
