import Q484.Crystal.ExceptionNeroFirstPeriodTower

namespace Q484.Crystal.NeroFirstCopy
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightFull Q484.HeightGrid Q484.Height.MarkedProjectionData
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

theorem firstVeluKernelRep {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {C : AbelianVariety L} {E : VectorExtension C}
    {e : C.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject C e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)
    {C' : AbelianVariety L}
    (base : C.pointsOver ℂ →+ C'.pointsOver ℂ) :
    ∃ h : base.ker → ℂ, h 0 = 0 ∧ (∀ t, data.projC (h t) = t.val) ∧
      (∀ t, t ≠ 0 → h t ∉ Set.range data.Λ) ∧
      ∀ z, base (data.projC z) ≠ 0 → ∀ t, z + h t ∉ Set.range data.Λ := by
  classical
  have lift (t : base.ker) : ∃ w : ℂ, data.projC w = t.val ∧ (t = 0 → w = 0) := by
    by_cases ht : t = 0
    · subst t
      exact ⟨0,map_zero _,fun _ => rfl⟩
    obtain ⟨w,hw⟩ := data.onto t.val
    exact ⟨w,hw,fun e => (ht e).elim⟩
  choose h hh hz using lift
  refine ⟨h,hz 0 rfl,hh,?_,?_⟩
  · intro t ht mem
    exact ht (Subtype.ext ((hh t).symm.trans ((data.exactness _).mpr mem)))
  · intro z hn t mem
    have eq := congrArg base ((data.exactness _).mpr mem)
    rw [map_add,hh,map_add,show base t.val = 0 from t.property,add_zero,map_zero] at eq
    exact hn eq

#print axioms firstVeluKernelRep
end Q484.Crystal.NeroFirstCopy
