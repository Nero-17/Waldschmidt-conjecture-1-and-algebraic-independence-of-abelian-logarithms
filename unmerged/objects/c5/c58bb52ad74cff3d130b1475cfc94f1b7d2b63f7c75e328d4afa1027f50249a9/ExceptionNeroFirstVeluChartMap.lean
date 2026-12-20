import Q484.Crystal.ExceptionNeroFirstVeluAffine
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

theorem firstVeluChartMap {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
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
    (a d : ℂ) (slopes : C.pointsOver ℂ → ℂ)
    (coord : ∀ v : ℂ × ℂ, base (data.projC v.1) ≠ 0 →
      (df v).2 - other.ζ (df v).1 =
        d / a * (v.2 - data.ζ v.1) - slopes (data.projC v.1) / a) :
    ∀ z, data.expV z = 0 → other.expV (df z) = 0 := by
  let src := fun (P : C.pointsOver ℂ) (b : ℂ) =>
    vectorLocalAtZero E e s P + vectorPairMap E (algebraMap L ℂ) (fun _ => c) b
  let dst := fun (P : C.pointsOver ℂ) (b : ℂ) =>
    vectorLocalAtZero E' e' s' (base P) +
      vectorPairMap E' (algebraMap L ℂ) (fun _ => c') (d / a * b - slopes P / a)
  let rep := fun (x : E.ambientPoints ℂ) (v : ℂ × ℂ) =>
    data.projC v.1 ≠ 0 ∧ src (data.projC v.1) v.2 = x
  let f := fun x : E.ambientPoints ℂ =>
    if h : ∃ v, rep x v then dst (data.projC h.choose.1) h.choose.2 else 0
  refine firstVeluAffine data other df base compat q hq f ?_
  intro v hv
  have hn : data.projC v.1 ≠ 0 := fun h => hv (by rw [h,map_zero])
  let b := v.2 - data.ζ v.1
  let x := src (data.projC v.1) b
  have h : ∃ w, rep x w := ⟨(v.1,b),hn,rfl⟩
  let w := h.choose
  have hw : data.projC w.1 ≠ 0 ∧ src (data.projC w.1) w.2 = x := h.choose_spec
  have e : data.expV (w.1,w.2 + data.ζ w.1) =
      data.expV (v.1,b + data.ζ v.1) :=
    (data.ch w.1 w.2 hw.1).trans (hw.2.trans (data.ch v.1 b hn).symm)
  have ep : data.projC w.1 = data.projC v.1 := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply data.proj _ (w.2 + data.ζ w.1 - (b + data.ζ v.1))
    change data.expV ((w.1,w.2 + data.ζ w.1) - (v.1,b + data.ζ v.1)) = 0
    rw [map_sub,e,sub_self]
  have ew : data.expV (v.1,w.2 + data.ζ v.1) = data.expV (v.1,b + data.ζ v.1) := by
    rw [data.ch _ _ hn, data.ch _ _ hn]
    change src (data.projC v.1) w.2 = x
    rw [← ep]
    exact hw.2
  have eb : w.2 = b := by
    apply sub_eq_zero.mp
    apply data.vertical
    rw [show ((0,w.2-b) : ℂ × ℂ) =
        (v.1,w.2 + data.ζ v.1) - (v.1,b + data.ζ v.1) by ext <;> simp <;> ring,
      map_sub,ew,sub_self]
  rw [coord v hv,compat v]
  change dst (data.projC v.1) b = f x
  unfold f
  rw [dif_pos h]
  change dst (data.projC v.1) b = dst (data.projC w.1) w.2
  rw [ep,eb]

#print axioms firstVeluChartMap
end Q484.Crystal.NeroFirstCopy
