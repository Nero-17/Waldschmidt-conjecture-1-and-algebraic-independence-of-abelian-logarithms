import Q484.SignedFull.ActualTailTrimArch
namespace Q484.HeightGrid
open Q484.Mixed MvPolynomial
variable {F K X V : Type} [Field F] [NormedField K] [IsUltrametricDist K] [Fintype X] [DecidableEq X]
def eraseRows {A : Type} [Zero A] (bad : Finset X) (D : Matrix X X A) :
    Matrix X X A := Matrix.of fun i j => if i ∈ bad then 0 else D i j

theorem erase_rows_bounds (σ : F →+* K) (raw : Matrix X X F)
    (op : Matrix X X (MvPolynomial V F)) (φ : MvPolynomial V F →+* K)
    (T : Matrix X X F) (bad : Finset X) {δ B C : ℝ} (hd : 0 ≤ δ) (hb : δ ≤ B) (hc : 0 ≤ C)
    (ht : ∀ i j, ‖σ (T i j)‖ ≤ C)
    (hr : ∀ i ∉ bad, ∀ j, ‖σ (raw i j)‖ ≤ B)
    (he : ∀ i ∉ bad, ∀ j, ‖σ (raw i j) - φ (op i j)‖ ≤ δ) :
    let D := (eraseRows bad op).map φ
    (raw.map σ - eraseRows bad (raw.map σ)).rank ≤ bad.card ∧
    (∀ i j, ‖eraseRows bad (raw.map σ) i j - D i j‖ ≤ δ) ∧
    (∀ i j, ‖(D * T.map σ) i j‖ ≤ B*C) := by
  intro D
  refine ⟨Q484.ReceivingFull.bad_rows σ raw _ bad ?_, ?_, ?_⟩
  · intro i hi j
    simp [eraseRows,hi]
  · intro i j
    by_cases hi : i ∈ bad
    · simpa [D,eraseRows,hi] using hd
    · simpa [D,eraseRows,hi] using he i hi j
  · intro i j
    rw [Matrix.mul_apply]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (hd.trans hb) hc)
    intro k _
    rw [norm_mul]
    refine mul_le_mul ?_ (ht k j) (norm_nonneg _) (hd.trans hb)
    by_cases hi : i ∈ bad
    · simpa [D,eraseRows,hi] using hd.trans hb
    simp only [D,eraseRows,Matrix.map_apply,Matrix.of_apply,if_neg hi]
    have h := IsUltrametricDist.norm_add_le_max (σ (raw i k)) (-(σ (raw i k) - φ (op i k)))
    rw [norm_neg,show σ (raw i k) + -(σ (raw i k) - φ (op i k)) = φ (op i k) by abel] at h
    exact h.trans (max_le (hr i hi k) ((he i hi k).trans hb))
#print axioms erase_rows_bounds
end Q484.HeightGrid
