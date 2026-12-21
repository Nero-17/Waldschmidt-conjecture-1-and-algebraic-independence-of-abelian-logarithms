import Q484.HeightSilvermanGeometric

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange

theorem height_nsmul_of_parallelogram {G : Type*} [AddCommGroup G]
    (h : G → ℝ) (law : ∀ x y, h (x + y) + h (x - y) = 2 * h x + 2 * h y)
    (m : ℕ) (z : G) : h (m • z) = (m : ℝ)^2 * h z := by
  have hz : h 0 = 0 := by
    have e := law 0 0
    simp only [add_zero, sub_zero] at e
    linarith
  suffices ∀ n : ℕ, h (n • z) = (n : ℝ)^2 * h z ∧
      h ((n+1) • z) = ((n : ℝ)+1)^2 * h z from (this m).1
  intro n
  induction n with
  | zero => simp [hz]
  | succ n ih =>
    have e := law ((n+1) • z) z
    rw [← succ_nsmul, show (n+1) • z - z = n • z by
      rw [succ_nsmul, add_sub_cancel_right], ih.1, ih.2] at e
    constructor
    · rw [Nat.cast_succ]
      exact ih.2
    · rw [Nat.cast_succ]
      linarith only [e]

theorem SilvermanGeometric.of_parallelogram {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (n : ℕ) (e : A.variety.left ⟶ space (Fin n) K)
    (closed : IsClosedImmersion e) (proj : e ≫ projection (Fin n) K = A.variety.hom)
    (h : A.pointsOver (AlgebraicClosure K) → ℝ) (C : ℝ)
    (law : ∀ x y, h (x + y) + h (x - y) = 2 * h x + 2 * h y)
    (comparison : ∀ z : A.pointsOver (AlgebraicClosure K), ∃ (b : Fin n)
        (hz : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)
        (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra K F)
        (σ : F →ₐ[K] AlgebraicClosure K) (x : Fin n → F),
        x b ≠ 0 ∧ (∀ i, σ (x i / x b) = pivotRatios e b z hz i) ∧
        |Height.logHeight x / Module.finrank ℚ F - h z| ≤ C) :
    SilvermanGeometric A :=
  ⟨n,e,closed,proj,h,C,height_nsmul_of_parallelogram h law,comparison⟩

#print axioms SilvermanGeometric.of_parallelogram
end Q484.AddChange
