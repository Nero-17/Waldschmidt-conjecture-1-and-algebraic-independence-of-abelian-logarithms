import JPackSevenMaximalCover
open Q484.Main CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem n7_recovery030_integral_chart_change
    {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {I K : Type} [Field K] [Fintype I]
    (y : Spec (.of L) ⟶ space I K) (i : I) (hi : inChart y i) :
    ∃ j, ∃ hj : inChart y j, ∃ a : I → valuationSubring p L,
      (∀ k, ‖affineCoord y i hi k‖ ≤ ‖affineCoord y i hi j‖) ∧
      (∀ k, (a k : L) = affineCoord y j hj k) ∧
      (∀ k, ‖affineCoord y j hj k‖ ≤ 1) ∧ (a i : L) ≠ 0 ∧
      ∀ r, ∀ hr : inChart y r, ∀ b : I → valuationSubring p L,
        (∀ k, (b k : L) = affineCoord y r hr k) →
        ∃ u : (valuationSubring p L)ˣ, (u : valuationSubring p L) = a r ∧
          (↑u⁻¹ : valuationSubring p L) = b j ∧
          (∀ k, a k = (u : valuationSubring p L) * b k ∧
            ‖(a k : L)‖ = ‖(b k : L)‖) ∧ (b i : L) ≠ 0 := by
  obtain ⟨j,hj,hmax,hne⟩ := n7_exists_normalized_chart y i hi
  let a : I → valuationSubring p L := fun k => ⟨affineCoord y j hj k,hmax k⟩
  refine ⟨j,hj,a,?_,fun _ => rfl,hmax,hne,?_⟩
  · intro k
    rw [affineCoord_mul y i j hi hj k,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hmax k)
  · intro r hr b hb
    obtain ⟨u,hu,hv,_,he⟩ := n7_chart_unit y j r hj hr a b (fun _ => rfl) hb
    refine ⟨u,hu,hv,fun k => ⟨(he k).1,(he k).2.2⟩,?_⟩
    rw [hb i]
    exact (affineCoord_ne y r hr i).mpr hi

end Q484.PackSeven
