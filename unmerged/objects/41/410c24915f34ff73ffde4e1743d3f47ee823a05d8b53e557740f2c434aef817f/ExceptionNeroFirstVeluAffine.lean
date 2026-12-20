import Q484.Crystal.ExceptionNeroFirstPeriodTower
import Q484.MixedSlots.FirstPeriodVeluPer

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

theorem firstVeluAffine {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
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
    (compat : ∀ v, other.projC (df v).1 = base (data.projC v.1))
    (q : ℂ) (hq : base (data.projC q) ≠ 0)
    (f : E.ambientPoints ℂ → E'.ambientPoints ℂ)
    (graph : ∀ v : ℂ × ℂ, base (data.projC v.1) ≠ 0 →
      vectorLocalAtZero E' e' s' (other.projC (df v).1) +
        vectorPairMap E' (algebraMap L ℂ) (fun _ => c') ((df v).2 - other.ζ (df v).1) =
      f (vectorLocalAtZero E e s (data.projC v.1) +
        vectorPairMap E (algebraMap L ℂ) (fun _ => c) (v.2 - data.ζ v.1))) :
    ∀ z, data.expV z = 0 → other.expV (df z) = 0 := by
  have eq (v : ℂ × ℂ) (hv : base (data.projC v.1) ≠ 0) :
      other.expV (df v) = f (data.expV v) := by
    have hn : data.projC v.1 ≠ 0 := by
      intro h
      exact hv (by rw [h,map_zero])
    have ht : other.projC (df v).1 ≠ 0 := by rwa [compat]
    have a := data.ch v.1 (v.2 - data.ζ v.1) hn
    have b := other.ch (df v).1 ((df v).2 - other.ζ (df v).1) ht
    rw [sub_add_cancel] at a b
    exact b.trans ((graph v hv).trans (congrArg f a.symm))
  intro z hz
  have hzero := data.proj z.1 z.2 hz
  have hh := eq (z + (q,0)) (by
    change base (data.projC (z.1+q)) ≠ 0
    rwa [map_add,hzero,zero_add])
  rw [map_add, map_add, map_add data.expV, hz, zero_add, ← eq (q,0) hq] at hh
  exact add_right_cancel (hh.trans (zero_add _).symm)

#print axioms firstVeluAffine
end Q484.Crystal.NeroFirstCopy
