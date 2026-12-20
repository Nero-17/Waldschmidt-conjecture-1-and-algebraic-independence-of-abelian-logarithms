import Q484.HeightComplex.MarkedArchLegendre
import Q484.HeightFull.RankStopStagePeriod

namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightGrid Q484.HeightFull Matrix
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} [Algebra L ℂ] {c g₂ : L}

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency true
theorem rankStopActualPeriod (data : MarkedArchClassical E e s c g₂)
    (hd : (twistPeriods data.Λ data.quasi).det = twistTau) :
    let U := (twistPeriods data.Λ data.quasi).adjugate
    let hΩ : U.det ≠ 0 := (twist_det _ hd).trans_ne Q484.Mixed.complexTorusPeriod_ne
    let Ω := canonicalFrame U hΩ
    (∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) ∧
    U.det = 2 * Real.pi * Complex.I ∧
    (Ω (1,0)).1 = data.periods.a ∧ (Ω (0,1)).1 = data.periods.b := by
  intro U hΩ Ω
  obtain ⟨hU,forward⟩ := rankStopStagePeriod _ hd
  refine ⟨hU,twist_det _ hd,?_,?_⟩
  · have h := congrFun (forward (1,0)) 0
    have ha : data.Λ (1,0) = data.periods.a := by rw [data.eq]; simp [FW.period]
    refine h.symm.trans ?_
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    change data.Λ (1,0) * 1 + data.Λ (0,1) * 0 = _
    rw [mul_one,mul_zero,add_zero,ha]
  · have h := congrFun (forward (0,1)) 0
    have hb : data.Λ (0,1) = data.periods.b := by rw [data.eq]; simp [FW.period]
    refine h.symm.trans ?_
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    change data.Λ (1,0) * 0 + data.Λ (0,1) * 1 = _
    rw [mul_zero,mul_one,zero_add,hb]

#print axioms rankStopActualPeriod
end Q484.Height
