import JLGeoCorpetDistance

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- The distance and comparison constant can be chosen separately on each
integral chart. Only an upper comparison with the local equation is used. -/
theorem actual_seven_corpet_of_gap
    (gap : ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
      [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
      (A : AbelianVariety K) (I : Type) [Fintype I]
      (f : A.variety.left ⟶ space I K) [IsClosedImmersion f],
      f ≫ projection I K = A.variety.hom →
      ∀ (i j : I), ∃ (d : A.pointsOver L → ℝ) (π : L) (N : ℕ) (ε : ℝ),
        π ≠ 0 ∧ 0 < ε ∧ ∀ (P : A.pointsOver L), (∃ m : ℕ, 0 < m ∧ m • P = 0) →
        ∀ (hj : inChart (P.toMul.left ≫ f) j),
        (∀ k, ‖affineCoord (P.toMul.left ≫ f) j hj k‖ ≤ 1) →
        0 ≤ d P ∧ ‖π ^ N‖ * d P ≤ ‖affineCoord (P.toMul.left ≫ f) j hj i‖ ∧
        (inChart (P.toMul.left ≫ f) i → ε ≤ d P)) :
    corpetReduction := by
  apply corpetReduction_of_chart_distance
  intro p hp L hL hzero halg hcomp hclosed dense K hK hKL M hfin hKM ht A I hI f hf hproj i j
  obtain ⟨d, π, N, ε, hπ, hε, control⟩ := gap p L dense K M A I f hproj i j
  refine ⟨d, ‖π ^ N‖⁻¹, ?_, ?_⟩
  · intro P tors hj integral
    have h := control P tors hj integral
    have hn : 0 < ‖π ^ N‖ := norm_pos_iff.mpr (pow_ne_zero _ hπ)
    exact ⟨h.1, (le_inv_mul_iff₀ hn).2 h.2.1⟩
  · intro P tors hj integral lim
    filter_upwards [lim.eventually (gt_mem_nhds hε)] with n hn
    exact fun hi => (not_lt_of_ge ((control (P n) (tors n) (hj n) (integral n)).2.2 hi)) hn
end Q484.Main
