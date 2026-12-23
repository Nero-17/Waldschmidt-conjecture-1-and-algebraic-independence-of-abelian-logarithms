import JPackSevenTorsionLower
import JPackSevenChartUnit
import JPackSevenTorsionCover
import JPackSevenChartPoint
import JPackSevenNoSequence
import JPackSevenOffNoSequence
open Q484.Main CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem n7_torsion_every_maximal_lower (model : N7ReductionCorpetInput)
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
    [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
    (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) (I : Type) [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom) (i : I) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : A.pointsOver L, (∃ k : ℕ, 0 < k ∧ k • P = 0) →
      inChart (P.toMul.left ≫ f) i → ∀ r : I, ∀ hr : inChart (P.toMul.left ≫ f) r,
      (∀ k, ‖affineCoord (P.toMul.left ≫ f) r hr k‖ ≤ 1) →
      c ≤ ‖affineCoord (P.toMul.left ≫ f) r hr i‖ := by
  obtain ⟨c,hc,hall⟩ := n7_torsion_image_uniform_lower model p L dense K M π hirr A I f hf i
  refine ⟨2 * c,by positivity,?_⟩
  intro P tors hi r hr hmax
  let y : Spec (.of L) ⟶ space I K := P.toMul.left ≫ f
  obtain ⟨j,hj,hjmax,hlower,_⟩ := hall y ⟨P,tors,rfl⟩ hi
  let a : I → valuationSubring p L := fun k => ⟨affineCoord y j hj k,hjmax k⟩
  let b : I → valuationSubring p L := fun k => ⟨affineCoord y r hr k,hmax k⟩
  obtain ⟨_,_,_,_,hunit⟩ := n7_chart_unit y j r hj hr a b (fun _ => rfl) (fun _ => rfl)
  exact hlower.trans_eq (hunit i).2.2

end Q484.PackSeven
