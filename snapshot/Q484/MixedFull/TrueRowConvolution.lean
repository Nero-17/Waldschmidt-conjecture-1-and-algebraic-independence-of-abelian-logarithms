import Q484.QuantFull.RowConvolution

namespace Q484.Mixed
open NumberField MvPolynomial Q484.Smooth Q484.QuantTheta
open scoped Classical
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] {d J : ℕ} {A B : ℝ}

private theorem scalarRow_coeff (x : F) (m : Empty →₀ ℕ) :
    (C x : MvPolynomial Empty F).coeff m = x := by
  have h : m = 0 := by ext i; exact Empty.elim i
  rw [h]
  simp

private theorem scalarRow_product (a b : (Fin d → ℕ) → F) (k : Fin d → ℕ) :
    jetConvolution (fun j => (C (a j) : MvPolynomial Empty F)) (fun j => C (b j)) k =
      C (jetConvolution a b k) := by
  simp only [jetConvolution, map_sum, map_mul]

theorem trueRowFinite [NumberField F] (l : FinitePlace F) (a b : (Fin d → ℕ) → F)
    (ha : ∀ j, (∑ i, j i) ≤ J → l (a j) ≤ A)
    (hb : ∀ j, (∑ i, j i) ≤ J → l (b j) ≤ B)
    (k : Fin d → ℕ) (hk : (∑ i, k i) ≤ J) :
    l (jetConvolution a b k) ≤ A * B := by
  have h := rowConvolutionFinite l (fun j => (C (a j) : MvPolynomial Empty F))
    (fun j => C (b j)) (A := A) (B := B)
    (fun j hj m => by rw [scalarRow_coeff]; exact ha j hj)
    (fun j hj m => by rw [scalarRow_coeff]; exact hb j hj) k hk 0
  rwa [scalarRow_product, scalarRow_coeff] at h

theorem trueRowArch (σ : F →+* ℂ) (a b : (Fin d → ℕ) → F)
    (ha : ∀ j, (∑ i, j i) ≤ J → ‖σ (a j)‖ ≤ A)
    (hb : ∀ j, (∑ i, j i) ≤ J → ‖σ (b j)‖ ≤ B)
    (k : Fin d → ℕ) (hk : (∑ i, k i) ≤ J) :
    ‖σ (jetConvolution a b k)‖ ≤ (Fintype.card (JetIndex d (J+1)) : ℝ) * (A * B) := by
  have h := jetConvolutionArch σ (fun j => (C (a j) : MvPolynomial Empty F))
    (fun j => C (b j)) (A := A) (B := B) (D := 0)
    (fun j _ => by simp)
    (fun j hj m => by rw [scalarRow_coeff]; exact ha j hj)
    (fun j hj m => by rw [scalarRow_coeff]; exact hb j hj) k hk 0
  rw [scalarRow_product, scalarRow_coeff] at h
  simpa only [Nat.cast_zero, zero_add, one_pow, one_mul] using h

end Q484.Mixed
