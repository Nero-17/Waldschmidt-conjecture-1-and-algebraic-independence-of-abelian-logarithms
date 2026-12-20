import Q484.Crystal.ExceptionNeroFirstVeluKernelRep
import Q484.Crystal.ExceptionNeroFirstVeluTracePer

namespace Q484.Crystal.NeroFirstCopy
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightFull Q484.HeightGrid Q484.Height.MarkedProjectionData
open Filter Topology Q484.MixedSlots
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

theorem firstVeluTraceKernel {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {C : AbelianVariety L} {E : VectorExtension C}
    {e : C.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject C e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)
    {C' : AbelianVariety L} {E' : VectorExtension C'}
    {e' : C'.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e']
    {s' : ∀ i, standardObject C' e' i ⟶ E'.total} {c' g₂' : L}
    (other : MarkedArchClassical E' e' s' c' g₂')
    (df : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ))
    (base : C.pointsOver ℂ →+ C'.pointsOver ℂ)
    (q : ℂ) (hq : base (data.projC q) ≠ 0)
    [Fintype base.ker] [DecidableEq base.ker]
    (a S : ℂ) (ha : a ≠ 0)
    (uniform : ∀ z, base (data.projC z) = other.projC (a*z))
    (first : ∀ v, (df v).1 = a*v.1)
    (second : ∀ v, (df v).2 = (S*v.1 + (Nat.card base.ker : ℂ)*v.2)/a)
    (trace : ∀ h : base.ker → ℂ, h 0 = 0 → (∀ t, data.projC (h t) = t.val) →
      (∀ t, t ≠ 0 → h t ∉ Set.range data.Λ) →
      ∀ z, base (data.projC z) ≠ 0 → (∀ t, z + h t ∉ Set.range data.Λ) →
      other.ζ (a*z) - ((∑ i, data.ζ (z+h i)) -
        (∑ i ∈ Finset.univ.erase (0:base.ker), data.ζ (h i)) + S*z)/a = 0) :
    ∀ z, data.expV z = 0 → other.expV (df z) = 0 := by
  obtain ⟨h,h0,rep,off,shift⟩ := firstVeluKernelRep data base
  have kill (i : base.ker) : base (data.projC (h i)) = 0 := by
    rw [rep]
    exact i.property
  refine firstVeluTracePer data other df base q hq h h0 kill a S ha uniform first ?_ ?_
  · intro v
    rw [second, Nat.card_eq_fintype_card]
  · intro z hz
    exact trace h h0 rep off z hz (shift z hz)

#print axioms firstVeluTraceKernel
end Q484.Crystal.NeroFirstCopy
