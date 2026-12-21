import Q484.Unnumbered20.FirstVariablePriceN6

namespace Q484.Unnumbered
open Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout
open scoped Classical NumberField

theorem firstWordEntryN7 {F ι : Type} [Field F] [NumberField F] {d : ℕ}
    (σ : F →ₐ[ℚ] ℂ) (ops : ι → Matrix (Fin d) (Fin d) F)
    {A : ℝ} (ha : 0 ≤ A) (h : ∀ a i j, ‖σ (ops a i j)‖ ≤ A)
    (w : List ι) (i j : Fin d) :
    ‖σ ((w.map ops).prod i j)‖ ≤ ((d : ℝ) * A)^w.length := by
  induction w generalizing i with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply, List.length_nil, pow_zero]
    split <;> simp
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply, map_sum, List.length_cons, pow_succ]
    calc
      _ ≤ ∑ k : Fin d, ‖σ (ops a i k * (w.map ops).prod k j)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _k : Fin d, A * ((d : ℝ) * A)^w.length := by
        apply Finset.sum_le_sum
        intro k _
        rw [map_mul, norm_mul]
        exact mul_le_mul (h a i k) (ih k) (norm_nonneg _) ha
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; ring

theorem firstWordBoundN7 {F : Type} [Field F] [NumberField F] {m ℓ d : ℕ}
    (ops : Fin (m*ℓ) × Bool → Matrix (Fin d) (Fin d) F)
    {A B : ℝ} (ha : 0 ≤ A)
    (letters : ∀ (σ : F →ₐ[ℚ] ℂ) a i j, ‖σ (ops a i j)‖ ≤ A)
    (budget : ∀ w : sliceWords m ℓ, ((d : ℝ)*A)^(word w).length ≤ B) :
    ∀ (σ : F →ₐ[ℚ] ℂ) (w : sliceWords m ℓ) i j,
      ‖σ (((word w).map ops).prod i j)‖ ≤ B := by
  intro σ w i j
  exact (firstWordEntryN7 σ ops ha (letters σ) (word w) i j).trans (budget w)

#print axioms firstWordBoundN7
end Q484.Unnumbered
