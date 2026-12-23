import Q484Recovery032
import Q484Recovery026
import Q484Recovery027
import JPackSevenScanlonCall
open Q484.PackSeven CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
theorem n7_corpet_model_of_flat (model : N7ReductionCorpetInput) : corpetModel := by
  intro p hp L hL hzero halg hcomp hclosed dense K hK hKL M hfin hKM ht A I hI f hf hproj i
  letI : IsDiscreteValuationRing (n7_integer_ring M) := n7_integer_dvr M
  obtain ⟨π,hirr⟩ := IsDiscreteValuationRing.exists_irreducible (n7_integer_ring M)
  obtain ⟨c,hc,hsep⟩ := n7_recovery026_torsion_lower model p L dense K M π hirr A I f hproj i
  refine ⟨c,hc,?_⟩
  intro P tors x hx
  rw [reductionDistance_eq]
  by_cases hz : x i = 0
  · exact Or.inl hz
  right
  obtain ⟨j,hj,hbound,hgap,_⟩ := hsep (P.toMul.left ≫ f) ⟨P,tors,rfl⟩ ((hx.mem i).mp hz)
  obtain ⟨k,hk⟩ := hx.unit
  have hu := hx.chart j hj k
  rw [hk] at hu
  have hunit : ‖x j‖ = 1 := by
    refine le_antisymm (hx.bound j) ?_
    calc
      1 = ‖x j * affineCoord (P.toMul.left ≫ f) j hj k‖ := by rw [← hu,norm_one]
      _ ≤ ‖x j‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hbound k)
  rw [hx.chart j hj i, norm_mul, hunit, one_mul]
  exact lt_of_lt_of_le (by linarith : c < 2 * c) hgap

theorem n7_corpet_alternatives
    (source : N7ReductionCorpetInput ∨
    (∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
      [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
      (A : AbelianVariety K) (I : Type) [Fintype I]
      (f : A.variety.left ⟶ space I K) [IsClosedImmersion f],
      f ≫ projection I K = A.variety.hom →
      ∀ (i j : I), ∃ (n : ℕ) (m : Fin n → ℕ) (D : Fin n → Set (A.pointsOver L))
        (err : ℝ) (w : Fin n → A.pointsOver L → ℝ),
        {P : A.pointsOver L | ¬ inChart (P.toMul.left ≫ f) i} = (⋃ l, D l) ∧
        (∀ l, ∃ B : ℝ, ∀ P : A.pointsOver L,
          (∃ k : ℕ, 0 < k ∧ k • P = 0) → P ∉ D l → w l P ≤ B) ∧
        ∀ P : A.pointsOver L, ∀ hj : inChart (P.toMul.left ≫ f) j,
        (∀ k, ‖affineCoord (P.toMul.left ≫ f) j hj k‖ ≤ 1) →
        inChart (P.toMul.left ≫ f) i →
        |Real.log (Finset.univ.sup' (show (Finset.univ : Finset I).Nonempty from
          ⟨j,Finset.mem_univ j⟩) (fun k => ‖affineCoord (P.toMul.left ≫ f) j hj k‖) /
          ‖affineCoord (P.toMul.left ≫ f) j hj i‖) - ∑ l, (m l : ℝ) * w l P| ≤ err)) : corpetModel := by
  rcases source with model | components
  · exact n7_corpet_model_of_flat model
  · exact corpetModel_of_reduction (n7_recovery032_corpet components)

#print axioms n7_corpet_alternatives
end Q484.Main
