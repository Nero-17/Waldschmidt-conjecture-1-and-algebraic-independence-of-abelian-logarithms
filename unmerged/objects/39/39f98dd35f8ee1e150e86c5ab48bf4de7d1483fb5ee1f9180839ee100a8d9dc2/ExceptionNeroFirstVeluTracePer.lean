import Q484.Crystal.ExceptionNeroFirstVeluZetaSlope
import Q484.Crystal.ExceptionNeroFirstVeluChartMap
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

theorem firstVeluTracePer {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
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
    {H : Type} [Fintype H] [Zero H] [DecidableEq H]
    (h : H → ℂ) (h0 : h 0 = 0)
    (kill : ∀ i, base (data.projC (h i)) = 0)
    (a S : ℂ) (ha : a ≠ 0)
    (uniform : ∀ z, base (data.projC z) = other.projC (a*z))
    (first : ∀ v, (df v).1 = a*v.1)
    (second : ∀ v, (df v).2 = (S*v.1 + (Fintype.card H : ℂ)*v.2)/a)
    (trace : ∀ z, base (data.projC z) ≠ 0 →
      other.ζ (a*z) - ((∑ i, data.ζ (z+h i)) -
        (∑ i ∈ Finset.univ.erase (0:H), data.ζ (h i)) + S*z)/a = 0) :
    ∀ z, data.expV z = 0 → other.expV (df z) = 0 := by
  obtain ⟨slope,hs⟩ := firstVeluZetaSlope data base h kill
  refine firstVeluChartMap data other df base (fun v => by rw [first, uniform]) q hq a
    (Fintype.card H : ℂ) slope ?_
  intro v hv
  have sum : (∑ i ∈ Finset.univ.erase (0:H), (data.ζ (v.1+h i) - data.ζ v.1)) =
      (∑ i, data.ζ (v.1+h i)) - (Fintype.card H : ℂ) * data.ζ v.1 := by
    have u := Finset.sum_erase_add Finset.univ
      (fun i => data.ζ (v.1+h i) - data.ζ v.1) (Finset.mem_univ (0:H))
    simp only [h0, add_zero, sub_self] at u
    rw [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [first, second, sub_eq_zero.mp (trace _ hv), hs _ hv, Finset.sum_sub_distrib, sum]
  field_simp
  <;> ring

#print axioms firstVeluTracePer
end Q484.Crystal.NeroFirstCopy
