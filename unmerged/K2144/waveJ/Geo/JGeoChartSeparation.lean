import Q484.Corpet25.Model

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- A bound for each integral affine chart suffices. The finite minimum
is taken before choosing the torsion point, with no nonempty-chart hypothesis. -/
theorem corpetReduction_of_chart_separation
    (sep : ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
      [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
      (A : AbelianVariety K) (I : Type) [Fintype I]
      (f : A.variety.left ⟶ space I K) [IsClosedImmersion f],
      f ≫ projection I K = A.variety.hom →
      ∀ i j : I, ∃ ε : ℝ, 0 < ε ∧
        ∀ (P : A.pointsOver L), (∃ n : ℕ, 0 < n ∧ n • P = 0) →
        inChart (P.toMul.left ≫ f) i →
        ∀ (hj : inChart (P.toMul.left ≫ f) j),
          (∀ k, ‖affineCoord (P.toMul.left ≫ f) j hj k‖ ≤ 1) →
          ε ≤ ‖affineCoord (P.toMul.left ≫ f) j hj i‖) :
    corpetReduction := by
  classical
  intro p hp L hL hzero halg hcomp hclosed dense K hK hKL M hfin hKM ht A I hI f hf hproj i
  choose radius positive lower using sep p L dense K M A I f hproj i
  obtain ⟨j₀, _, least⟩ := Finset.exists_min_image (Finset.univ : Finset I) radius
    ⟨i, Finset.mem_univ i⟩
  refine ⟨radius j₀, positive j₀, ?_⟩
  intro P tors j hj a chart δ hd hδ hz hi
  have small : ‖(a i : L)‖ < δ := Ideal.Quotient.eq_zero_iff_mem.mp hz
  rw [chart i] at small
  have bound : ∀ k, ‖affineCoord (P.toMul.left ≫ f) j hj k‖ ≤ 1 := by
    intro k
    rw [← chart k]
    exact (a k).property
  exact (not_lt_of_ge ((least j (Finset.mem_univ j)).trans (lower j P tors hi hj bound)))
    (small.trans (lt_of_lt_of_le hδ (min_le_left _ _)))

#print axioms corpetReduction_of_chart_separation
end Q484.Main
