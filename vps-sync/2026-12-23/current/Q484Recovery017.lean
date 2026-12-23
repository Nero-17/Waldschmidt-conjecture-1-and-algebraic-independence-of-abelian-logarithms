import Q484Recovery005
import Q484Recovery012
import Q484Recovery035
open Q484.Main CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem n7_recovery017_all_maximal (model : N7ReductionCorpetInput)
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
      let y := P.toMul.left ≫ f
      inChart y i →
      (∃ j, ∃ hj : inChart y j, ∀ k, ‖affineCoord y j hj k‖ ≤ 1) ∧
      ∀ r, ∀ hr : inChart y r, (∀ k, ‖affineCoord y r hr k‖ ≤ 1) →
        2*c ≤ ‖affineCoord y r hr i‖ ∧
        ∀ b : L, ‖b - affineCoord y r hr i‖ ≤ c → c ≤ ‖b‖ ∧ b ≠ 0 := by
  obtain ⟨c,hc,h⟩ := n7_torsion_image_uniform_lower model p L dense K M π hirr A I f hf i
  refine ⟨c,hc,?_⟩
  intro P hP y hi
  obtain ⟨j,hj,hm,hl,_⟩ := h y ⟨P,hP,rfl⟩ hi
  refine ⟨⟨j,hj,hm⟩,?_⟩
  intro r hr _hrmax
  have lower : 2*c ≤ ‖affineCoord y r hr i‖ := by
    rw [affineCoord_mul y j r hj hr i,norm_mul] at hl
    exact hl.trans (mul_le_of_le_one_left (norm_nonneg _) (hm r))
  refine ⟨lower,?_⟩
  intro b hb
  have rev := norm_sub_norm_le (affineCoord y r hr i) b
  rw [norm_sub_rev] at rev
  have hb' : c ≤ ‖b‖ := by linarith only [lower,rev,hb]
  exact ⟨hb',norm_pos_iff.mp (hc.trans_le hb')⟩
#print axioms n7_recovery017_all_maximal
end Q484.PackSeven
