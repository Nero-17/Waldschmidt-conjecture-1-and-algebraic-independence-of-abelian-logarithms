import Q484.MixedFull.PhysicalJetCorrections

namespace Q484.CompareFull.Split
open MvPolynomial
open scoped Classical

theorem towerCorrectedEvalUnit {V F K : Type} [Field F] [NormedField K]
    [IsUltrametricDist K] (φ : MvPolynomial V F →+* K)
    (hunit : ∀ v, ‖φ (X v)‖ ≤ 1)
    (f : MvPolynomial V F) (H : ℝ)
    (hc : ∀ m, ‖φ (C (f.coeff m))‖ ≤ (2 : ℝ)^H) :
    ‖φ f‖ ≤ (2 : ℝ)^H := by
  classical
  have hterm (m : V →₀ ℕ) : ‖φ (monomial m (f.coeff m))‖ ≤ (2 : ℝ)^H := by
    rw [MvPolynomial.monomial_eq, map_mul, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hc m)
    unfold Finsupp.prod
    rw [map_prod, norm_prod]
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro v _
    rw [map_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hunit v)
  have hsum (s : Finset (V →₀ ℕ)) :
      ‖∑ m ∈ s, φ (monomial m (f.coeff m))‖ ≤ (2 : ℝ)^H := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, norm_zero]; positivity
    | @insert m s hm ih =>
      rw [Finset.sum_insert hm]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hterm m) ih)
  convert hsum f.support using 1
  rw [← map_sum]
  exact congrArg (fun g => ‖φ g‖) (MvPolynomial.as_sum f)

theorem towerCorrectedProductEval {V I F K : Type} [Fintype I] [Field F]
    [NormedField K] [IsUltrametricDist K] (φ : MvPolynomial V F →+* K)
    (σ : F →+* K) (hC : ∀ a, φ (C a) = σ a) (hunit : ∀ v, ‖φ (X v)‖ ≤ 1)
    (raw : Matrix I I (MvPolynomial V F)) (U : Matrix I I F)
    (B T c : ℕ) (recvHeight H : ℝ)
    (hb : max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (T.factorial : ℝ)^c) ≤ (2 : ℝ)^H)
    (hc : ∀ i j m, ‖σ (((raw * U.map (C : F →+* MvPolynomial V F)) i j).coeff m)‖ ≤
      max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (T.factorial : ℝ)^c)) :
    ∀ i j, ‖(raw.map φ * U.map σ) i j‖ ≤ (2 : ℝ)^H := by
  intro i j
  have he : (raw.map φ * U.map σ) i j =
      φ ((raw * U.map (C : F →+* MvPolynomial V F)) i j) := by
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, hC]
  rw [he]
  apply towerCorrectedEvalUnit φ hunit
  intro m
  rw [hC]
  exact (hc i j m).trans hb

end Q484.CompareFull.Split
