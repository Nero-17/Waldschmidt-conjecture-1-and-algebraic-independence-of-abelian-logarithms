import Q484.Main.Corpet

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.Main
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Corpet, Thm 0.2 and Prop 1.1(ii), for the inverse image of a
coordinate hyperplane. In an integral chart the reduction of its equation
vanishes only if the torsion point lies on the hyperplane, for sufficiently
small reduction radii. The radius is uniform in the point and chart. -/
def corpetReduction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
      [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
      (A : AbelianVariety K) (I : Type) [Fintype I]
      (f : A.variety.left ⟶ space I K) [IsClosedImmersion f],
      f ≫ projection I K = A.variety.hom →
      ∀ i : I, ∃ ε : ℝ, 0 < ε ∧
        ∀ (P : A.pointsOver L), (∃ n : ℕ, 0 < n ∧ n • P = 0) →
        ∀ (j : I) (hj : inChart (P.toMul.left ≫ f) j)
          (a : I → valuationSubring p L),
          (∀ k, (a k : L) = affineCoord (P.toMul.left ≫ f) j hj k) →
          ∀ (δ : ℝ) (hd : 0 < δ), δ < min ε 1 →
          Ideal.Quotient.mk (Q484.Local.reductionIdeal (valuationSubring p L)
            (fun b => b.property) (local_norm p L).2.1 δ hd) (a i) = 0 →
          ¬ inChart (P.toMul.left ≫ f) i

theorem corpetModel_of_reduction (h : corpetReduction) : corpetModel := by
  intro p hp L hL hzero halg hcomp hclosed dense K hK hKL M hfin hKM ht A I hI f hf hproj i
  obtain ⟨ε, he, sep⟩ := h p L dense K M A I f hproj i
  obtain ⟨c, hc, hce⟩ := exists_between (lt_min he zero_lt_one)
  obtain ⟨δ, hcd, hde⟩ := exists_between hce
  refine ⟨c, hc, ?_⟩
  intro P tors x hx
  rw [reductionDistance_eq]
  by_cases small : ‖x i‖ ≤ c
  · left
    obtain ⟨j, hj⟩ := hx.unit
    have hj' := (hx.mem j).mp (show x j ≠ 0 by rw [hj]; exact one_ne_zero)
    let a : I → valuationSubring p L := fun k => ⟨x k, hx.bound k⟩
    have chart : ∀ k, (a k : L) = affineCoord (P.toMul.left ≫ f) j hj' k := by
      intro k
      change x k = _
      simpa only [hj, one_mul] using hx.chart j hj' k
    by_contra hi
    refine sep P tors j hj' a chart δ (hc.trans hcd) hde ?_ ((hx.mem i).mp hi)
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    exact small.trans_lt hcd
  · exact Or.inr (lt_of_not_ge small)

end
end Q484.Main
