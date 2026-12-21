import Q484.Main.Corpet
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
variable (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L]
  [NormedAlgebra ℚ_[p] L] {K I : Type} [Field K] [Algebra K L] [Fintype I]
  {A : AbelianVariety K} (f : A.variety.left ⟶ space I K)
  (P : A.pointsOver L) (x : I → L) (hx : Normalized (P.toMul.left ≫ f) x)
  (i : I)
theorem normalized_distance_le_iff_reductions (c : ℝ) (hc : 0 ≤ c) :
    reductionDistance p L (x i) (hx.bound i) ≤ c ↔
    ∀ (δ : ℝ) (hδ : c < δ),
      Ideal.Quotient.mk (Q484.Local.reductionIdeal (valuationSubring p L)
        (fun b => b.property) (local_norm p L).2.1 δ (hc.trans_lt hδ))
        ⟨x i, hx.bound i⟩ = 0 := by
  rw [reductionDistance_eq]
  constructor
  · intro h δ hδ
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h.trans_lt hδ)
  · intro h
    by_contra! hlt
    obtain ⟨δ, hδ, hsmall⟩ := exists_between hlt
    have hnorm : ‖x i‖ < δ := Ideal.Quotient.eq_zero_iff_mem.mp (h δ hδ)
    exact lt_asymm hsmall hnorm
theorem normalized_distance_lower_of_nonzero_reduction
    (δ : ℝ) (hd : 0 < δ)
    (h : Ideal.Quotient.mk (Q484.Local.reductionIdeal (valuationSubring p L)
      (fun b => b.property) (local_norm p L).2.1 δ hd)
      ⟨x i, hx.bound i⟩ ≠ 0) :
    δ ≤ reductionDistance p L (x i) (hx.bound i) := by
  rw [reductionDistance_eq]
  exact le_of_not_gt fun hlt => h (Ideal.Quotient.eq_zero_iff_mem.mpr hlt)
end Q484.Main
