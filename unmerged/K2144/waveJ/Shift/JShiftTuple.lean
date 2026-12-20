import Q484.Rank.ComponentDense
import Q484.Rank.TupleAllPlaces

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] schemePointZariski

/-- A closed subgroup contains the tuple image exactly when it contains
some positive multiple of the tuple. -/
theorem tuple_image_iff_all_closed_multiples
    {K J : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [Fintype J] {A : AbelianVariety K} {x : J → A.points}
    (F : FamilyGeometry A x) (H : AddSubgroup F.P.points)
    (hc : IsClosed (H : Set F.P.points)) :
    (F.B.trivialExtension.pointMap F.P.trivialExtension F.f).range ≤ H ↔
      ∃ m : ℕ, 0 < m ∧ m • F.point ∈ H := by
  constructor
  · intro h
    obtain ⟨a,z,ha,hz,_⟩ := component_variety_dense F.P F.B F.f F.point F.image
    exact ⟨a, ha, h ⟨z,hz⟩⟩
  · rintro ⟨m, hm, hx⟩ y hy
    rw [F.image] at hy
    have h := component_subset_multiple (pointTranslation_continuous F.P.variety)
      (pointNegation_continuous F.P.variety) F.point hm hy
    refine closure_minimal (s := (AddSubgroup.zmultiples (m • F.point) : Set F.P.points))
      ?_ hc h
    intro t ht
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ht
    exact H.zsmul_mem hx k

end
end Q484.Rank
