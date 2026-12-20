import Q484.HeightFull.RankArchTorusSectionRead
import Q484.HeightComplex.MarkedArchAddition
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
noncomputable section
variable {L F : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field F] [Algebra L F]
    {A : AbelianVariety L} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ : L) (data : MarkedArchClassical E e s c g₂)

variable (k : Fin E.degree) (σ : F →ₐ[L] ℂ)
include data σ in
theorem rankArchTorusSectionOdd (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (x : E.ambientPoints F) (hx : E.project _ x ≠ 0) :
    rankArchTorusSectionBeta E e s c k (-x) = -rankArchTorusSectionBeta E e s c k x := by
  let v := AddMonoidHom.id (E.ambientPoints F)
  let π : E.ambientPoints F →+ A.pointsOver F := E.project _
  let φ := AddEquiv.refl (A.pointsOver F)
  have read := rankArchTorusSectionRead E e s c g₂ data k σ deg hc hs v π φ (fun _ => rfl)
  let embC := restrictPoints A.variety (changeArrow σ)
  let h := restrictPoints E.total (changeArrow σ)
  let β : E.ambientPoints F → F := rankArchTorusSectionBeta E e s c k
  have nonzero : embC (π x) ≠ 0 := by
    letI : Algebra F ℂ := σ.toRingHom.toAlgebra
    have : Epi (changeArrow σ).left := fieldSpecMap_epi F ℂ
    exact (map_ne_zero_iff _ (restrictPoints_injective A.variety (changeArrow σ))).mpr hx
  obtain ⟨z,hz⟩ := data.onto (embC (π x))
  have nz : data.projC z ≠ 0 := hz.trans_ne nonzero
  have eval (u : E.ambientPoints F) (w : ℂ) (hu : π u ≠ 0)
      (hw : data.projC w = embC (π u)) :
      data.expV (w,σ (β u) + data.ζ w) = h u := by
    rw [data.ch w _ (hw.trans_ne (by
      letI : Algebra F ℂ := σ.toRingHom.toAlgebra
      have : Epi (changeArrow σ).left := fieldSpecMap_epi F ℂ
      exact (map_ne_zero_iff _ (restrictPoints_injective A.variety (changeArrow σ))).mpr hu)),hw]
    exact (read u hu).symm
  have neg := eval (-x) (-z) (by rw [map_neg]; exact neg_ne_zero.mpr hx)
    (by rw [map_neg,hz,map_neg π,map_neg embC])
  have eq := congrArg₂ (· + ·) neg (eval x z hx hz)
  rw [← map_add,Prod.mk_add_mk,neg_add_cancel,data.chartOddZeta z (mt (data.hz z).mp nz),
    map_neg h,neg_add_cancel] at eq
  have he := data.vertical _ eq
  apply σ.injective
  change σ (β (-x)) = σ (-β x)
  rw [map_neg]
  linear_combination he

#print axioms rankArchTorusSectionOdd
end
end Q484.HeightFull




