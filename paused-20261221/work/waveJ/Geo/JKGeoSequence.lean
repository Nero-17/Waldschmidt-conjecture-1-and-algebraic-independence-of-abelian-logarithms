import JGeoChartSeparation

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- The sequential separation criterion is needed only on one integral
chart at a time. A non-uniform chart would supply a sequence off the
hyperplane with its defining equation tending to zero. -/
theorem corpetReduction_of_torsion_sequences
    (seq : ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
      [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
      (A : AbelianVariety K) (I : Type) [Fintype I]
      (f : A.variety.left ⟶ space I K) [IsClosedImmersion f],
      f ≫ projection I K = A.variety.hom →
      ∀ (i j : I) (P : ℕ → A.pointsOver L),
      (∀ n, ∃ m : ℕ, 0 < m ∧ m • P n = 0) →
      ∀ (hj : ∀ n, inChart ((P n).toMul.left ≫ f) j),
      (∀ n k, ‖affineCoord ((P n).toMul.left ≫ f) j (hj n) k‖ ≤ 1) →
      Tendsto (fun n => ‖affineCoord ((P n).toMul.left ≫ f) j (hj n) i‖)
        atTop (𝓝 0) →
      ∀ᶠ n in atTop, ¬ inChart ((P n).toMul.left ≫ f) i) :
    corpetReduction := by
  classical
  apply corpetReduction_of_chart_separation
  intro p hp L hL hzero halg hcomp hclosed dense K hK hKL M hfin hKM ht A I hI f hf hproj i j
  by_contra! h
  have bad (n : ℕ) := h (1 / ((n : ℝ) + 1)) (by positivity)
  choose P tors off hj integral small using bad
  have lim : Tendsto (fun n => ‖affineCoord ((P n).toMul.left ≫ f) j (hj n) i‖)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun n => (small n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := (seq p L dense K M A I f hproj i j P tors hj integral lim).exists
  exact hn (off n)

#print axioms corpetReduction_of_torsion_sequences
end Q484.Main
