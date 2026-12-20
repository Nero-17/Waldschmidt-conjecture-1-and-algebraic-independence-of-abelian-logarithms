import Q484.Crystal.ExceptionNeroFirstVeluScaleActual
import Q484.HeightFull.VectorArchWp
import Q484.MixedSlots.ThreeShiftUniform
open scoped PeriodPair
namespace Q484.Crystal.NeroFirstCopy
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightFull Q484.HeightGrid Q484.Height.MarkedProjectionData
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

theorem firstVeluArchPair {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {C : AbelianVariety L} {E : VectorExtension C}
    {e : C.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject C e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)
    (ho : 0 < (data.periods.a / data.periods.b).im) (hx : data.X = FW.wp data.periods) :
    ∃ P : PeriodPair, data.X = P.weierstrassP ∧ Set.range data.Λ = (P.lattice : Set ℂ) := by
  let hi := Q484.MixedSlots.threeShiftOrient _ _ ho
  let P : PeriodPair := ⟨data.periods.a,data.periods.b,hi⟩
  refine ⟨P,?_,?_⟩
  · have hp : vectorArchPeriods data.periods.a data.periods.b hi = data.periods := by
      have aux (p : FW.Periods) (h : LinearIndependent ℝ ![p.a,p.b]) : vectorArchPeriods p.a p.b h = p := by cases p; rfl
      exact aux data.periods hi
    unfold P
    rw [vectorArchWp,hp,hx]
  · ext z
    constructor
    · rintro ⟨v,rfl⟩
      rw [data.eq]
      exact P.mem_lattice.mpr ⟨v.1,v.2,rfl⟩
    · intro hz
      obtain ⟨m,n,hm⟩ := P.mem_lattice.mp hz
      exact ⟨(m,n),(data.eq (m,n)).trans hm⟩
theorem firstVeluScaleArch {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {C : AbelianVariety L} {E : VectorExtension C}
    {e : C.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject C e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)
    {C' : AbelianVariety L}
    {E' : VectorExtension C'} {e' : C'.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e']
    {s' : ∀ i, standardObject C' e' i ⟶ E'.total} {c' g₂' : L}
    (other : MarkedArchClassical E' e' s' c' g₂')
    (base : C.pointsOver ℂ →+ C'.pointsOver ℂ) [Fintype base.ker] [DecidableEq base.ker]
    (h : base.ker → ℂ)
    (hh : ∀ t, data.projC (h t) = t.val)
    (a : ℂ) (ha : a ≠ 0) (uniform : ∀ z, base (data.projC z) = other.projC (a*z))
    (ho : 0 < (data.periods.a / data.periods.b).im) (hx : data.X = FW.wp data.periods)
    (ho' : 0 < (other.periods.a / other.periods.b).im) (hy : other.X = FW.wp other.periods)
    (z : ℂ) :
    other.X (a*z) = ((∑ i, data.X (z+h i)) -
      ∑ i ∈ Finset.univ.erase (0 : base.ker), data.X (h i)) / a^2 := by
  obtain ⟨P,hX,hp⟩ := firstVeluArchPair data ho hx
  obtain ⟨Q,hY,hq⟩ := firstVeluArchPair other ho' hy
  exact firstVeluScaleActual data other base h hh a ha uniform P Q hX hY hp hq z

#print axioms firstVeluArchPair
#print axioms firstVeluScaleArch
end Q484.Crystal.NeroFirstCopy
