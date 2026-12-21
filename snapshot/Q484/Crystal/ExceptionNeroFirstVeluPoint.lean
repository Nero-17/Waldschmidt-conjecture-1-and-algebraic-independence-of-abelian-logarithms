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

theorem firstVeluPoint {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {C : AbelianVariety L} {E : VectorExtension C}
    {e : C.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject C e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)
    {C' : AbelianVariety L} {E' : VectorExtension C'}
    {e' : C'.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e']
    {s' : ∀ i, standardObject C' e' i ⟶ E'.total} {c' g₂' : L}
    (other : MarkedArchClassical E' e' s' c' g₂')
    (base : C.pointsOver ℂ →+ C'.pointsOver ℂ) (sur : Function.Surjective base) :
    ∃ q : ℂ, data.projC q ≠ 0 ∧ base (data.projC q) ≠ 0 := by
  obtain ⟨z,hz⟩ : ∃ z : ℂ, z ∉ Set.range other.Λ := by
    by_contra! h
    apply Set.not_countable_univ (α := ℝ)
    exact ((Set.countable_range other.Λ).preimage Complex.ofReal_injective).mono
      (fun x _ => h (x : ℂ))
  have hn : other.projC z ≠ 0 := fun h => hz ((other.exactness z).mp h)
  obtain ⟨P,hP⟩ := sur (other.projC z)
  obtain ⟨q,hq⟩ := data.onto P
  have h : base (data.projC q) ≠ 0 := by rwa [hq,hP]
  exact ⟨q,fun hq0 => h (by rw [hq0,map_zero]),h⟩

#print axioms firstVeluPoint
end Q484.Crystal.NeroFirstCopy
