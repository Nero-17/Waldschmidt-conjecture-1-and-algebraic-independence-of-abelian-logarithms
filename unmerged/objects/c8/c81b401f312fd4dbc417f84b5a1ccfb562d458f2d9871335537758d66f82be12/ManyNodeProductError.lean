import Q484.Compression.StationError
namespace Q484.JointCrystal
open Q484.Smooth Q484.Compression Matrix
open scoped Classical
set_option maxHeartbeats 750000
variable {I L : Type} [Fintype I] [DecidableEq I]

theorem manyNodeProductRank (U V : L → Matrix I I ℂ) (cost : L → ℕ)
    (h : ∀ l, (U l - V l).rank ≤ cost l) (w : List L) :
    ((w.map U).prod - (w.map V).prod).rank ≤ (w.map cost).sum := by
  induction w with
  | nil => simp
  | cons l w ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    rw [show U l * (w.map U).prod - V l * (w.map V).prod =
      (U l - V l) * (w.map U).prod + V l * ((w.map U).prod - (w.map V).prod) by
        rw [sub_mul,mul_sub]; abel]
    exact (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add
      ((Matrix.rank_mul_le_left _ _).trans (h l))
      ((Matrix.rank_mul_le_right _ _).trans ih))

theorem manyNodeProductError (U V : L → Matrix I I ℂ) (cost : L → ℕ)
    {B δ : ℝ} (hB : 1 ≤ B) (hd : 0 ≤ δ)
    (hv : ∀ l i j, ‖V l i j‖ + δ ≤ B)
    (h : ∀ l, ∃ H E, U l = V l + H + E ∧ H.rank ≤ cost l ∧ ∀ i j, ‖E i j‖ ≤ δ)
    (w : List L) :
    ∃ H E, (w.map U).prod = (w.map V).prod + H + E ∧ H.rank ≤ (w.map cost).sum ∧
      ∀ i j, ‖E i j‖ ≤ (Fintype.card I : ℝ)^w.length * (w.length + 1 : ℕ) * B^w.length * δ := by
  choose H E he hr hb using h
  let T := fun l => V l + E l
  have ht (l : L) : (U l - T l).rank ≤ cost l := by
    rw [show U l - T l = H l by rw [he]; unfold T; abel]
    exact hr l
  have ha (l : L) (i j : I) : entryApprox B δ (T l i j) (V l i j) := by
    change entryApprox B δ (V l i j + E l i j) _
    refine ⟨(norm_add_le _ _).trans ((add_le_add le_rfl (hb l i j)).trans (hv l i j)),
      (le_add_of_nonneg_right hd).trans (hv l i j),?_⟩
    rw [add_sub_cancel_left]
    exact hb l i j
  refine ⟨(w.map U).prod - (w.map T).prod,(w.map T).prod - (w.map V).prod,
    by abel,manyNodeProductRank U T cost ht w,?_⟩
  exact rounded_word_error T V B δ hB hd ha w

#print axioms manyNodeProductError
end Q484.JointCrystal

