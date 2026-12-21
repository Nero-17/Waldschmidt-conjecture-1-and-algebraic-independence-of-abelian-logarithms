import JKGeoSequence

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- The distance and comparison constant can be chosen separately on each
integral chart. Only an upper comparison with the local equation is used. -/
theorem corpetReduction_of_chart_distance
    (distance : ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
      [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
      (A : AbelianVariety K) (I : Type) [Fintype I]
      (f : A.variety.left ⟶ space I K) [IsClosedImmersion f],
      f ≫ projection I K = A.variety.hom →
      ∀ (i j : I), ∃ (d : A.pointsOver L → ℝ) (C : ℝ),
      (∀ (P : A.pointsOver L), (∃ m : ℕ, 0 < m ∧ m • P = 0) →
        ∀ (hj : inChart (P.toMul.left ≫ f) j),
        (∀ k, ‖affineCoord (P.toMul.left ≫ f) j hj k‖ ≤ 1) →
        0 ≤ d P ∧ d P ≤ C * ‖affineCoord (P.toMul.left ≫ f) j hj i‖) ∧
      (∀ (P : ℕ → A.pointsOver L),
        (∀ n, ∃ m : ℕ, 0 < m ∧ m • P n = 0) →
        ∀ (hj : ∀ n, inChart ((P n).toMul.left ≫ f) j),
        (∀ n k, ‖affineCoord ((P n).toMul.left ≫ f) j (hj n) k‖ ≤ 1) →
        Tendsto (fun n => d (P n)) atTop (𝓝 0) →
        ∀ᶠ n in atTop, ¬ inChart ((P n).toMul.left ≫ f) i)) :
    corpetReduction := by
  apply corpetReduction_of_torsion_sequences
  intro p hp L hL hzero halg hcomp hclosed dense K hK hKL M hfin hKM ht A I hI f hf hproj i j
  intro P tors hj integral lim
  obtain ⟨d, C, compareDist, eventual⟩ := distance p L dense K M A I f hproj i j
  have bounds := fun n => compareDist (P n) (tors n) (hj n) (integral n)
  apply eventual P tors hj integral
  refine squeeze_zero (fun n => (bounds n).1) (fun n => (bounds n).2) ?_
  simpa only [mul_zero] using lim.const_mul C

#print axioms corpetReduction_of_chart_distance
end Q484.Main
