import Q484.HeightFull.RankStopActualFrame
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
theorem rankStopTowerPeriods (data : MarkedArchClassical E e s c g₂)
    (hd : (twistPeriods data.Λ data.quasi).det = twistTau) :
    let U := (twistPeriods data.Λ data.quasi).adjugate
    let hΩ : U.det ≠ 0 := (twist_det _ hd).trans_ne Q484.Mixed.complexTorusPeriod_ne
    let Ω := canonicalFrame U hΩ
    ∀ v : ℤ × ℤ, Ω (v.1,v.2) = (data.Λ v,data.quasi v) := by
  intro U hΩ Ω v
  have h (f : ℤ × ℤ →+ ℂ) : f v = f (1,0) * v.1 + f (0,1) * v.2 := by
    have part : v = v.1 • ((1,0) : ℤ × ℤ) + v.2 • ((0,1) : ℤ × ℤ) := by
      ext <;> simp
    exact (congrArg f part).trans (by rw [map_add, map_zsmul, map_zsmul, zsmul_eq_mul,
      zsmul_eq_mul, mul_comm (v.1 : ℂ), mul_comm (v.2 : ℂ)])
  have forward := (rankStopStagePeriod _ hd).2 ((v.1 : ℂ),(v.2 : ℂ))
  apply Prod.ext
  · have hx := congrFun forward 0
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two] at hx
    exact hx.symm.trans (h data.Λ).symm
  · have hy := congrFun forward 1
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two] at hy
    exact hy.symm.trans (h data.quasi).symm

#print axioms rankStopTowerPeriods
end Q484.Height
