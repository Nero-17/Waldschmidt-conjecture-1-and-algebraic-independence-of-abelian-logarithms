import Q484.SignedFull.DirectFinalJetUnpack

namespace Q484.Signed.Direct
variable {R K L I J : Type} [Semiring R] [NormedField K] [IsUltrametricDist K]

theorem finalJetConvSum (ψ : R →+* K) (s : Finset L) (w : L → R)
    (a : L → I → J → K) (b : L → I → J → R) {W ε : ℝ}
    (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hw : ∀ l ∈ s, ‖ψ (w l)‖ ≤ W)
    (h : ∀ l ∈ s, ∀ i j, ‖a l i j - ψ (b l i j)‖ ≤ ε)
    (i : I) (j : J) :
    ‖(∑ l ∈ s, ψ (w l) * a l i j) - ψ (∑ l ∈ s, w l * b l i j)‖ ≤ W * ε := by
  rw [map_sum, ← Finset.sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hW hε)
  intro l hl
  rw [map_mul, ← mul_sub, norm_mul]
  exact mul_le_mul (hw l hl) (h l hl i j) (norm_nonneg _) hW

theorem finalJetConvMatrix (ψ : R →+* K) (s : Finset L) (w : L → R)
    (a : L → Matrix I J K) (b : L → Matrix I J R) {W ε : ℝ}
    (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hw : ∀ l ∈ s, ‖ψ (w l)‖ ≤ W)
    (h : ∀ l ∈ s, ∀ i j, ‖a l i j - ψ (b l i j)‖ ≤ ε)
    (i : I) (j : J) :
    ‖(∑ l ∈ s, ψ (w l) • a l) i j - ψ ((∑ l ∈ s, w l • b l) i j)‖ ≤ W * ε := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact finalJetConvSum ψ s w (fun l i j => a l i j) (fun l i j => b l i j) hW hε hw h i j

#print axioms finalJetConvSum
#print axioms finalJetConvMatrix
end Q484.Signed.Direct
