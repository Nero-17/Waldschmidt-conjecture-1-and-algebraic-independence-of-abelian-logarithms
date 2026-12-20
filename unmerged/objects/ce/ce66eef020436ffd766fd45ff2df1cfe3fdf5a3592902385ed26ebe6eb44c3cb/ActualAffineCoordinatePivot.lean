import Q484.Local.HyperplaneChart
import Q484.HeightFull.VectorOriginLift
import Q484.AddChange.Pivot
import Q484.AddSection.Eval
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.Local Q484.AddChange
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]

noncomputable def actualAffinePivotRatio (j : Fin 3) :
    Γ((vectorOpen A (e ⁻¹ᵁ U K 2)).left, ⊤) :=
  (vectorOpenStandard A e 2).hom.left.appTop
    ((Scheme.ΓSpecIso (.of Γ(A.variety.left,e ⁻¹ᵁ U K 2))).inv
      (e.app (U K 2) (sectionEquiv K 2 (ratio K 2 j))))

theorem actualAffinePivot
    (x : Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen A (e ⁻¹ᵁ U K 2))
    (y : A.pointsOver ℂ) (hp : x ≫ vectorOpenMap A (e ⁻¹ᵁ U K 2) = y.toMul)
    (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2) (j : Fin 3) :
    ev x (-actualAffinePivotRatio e j) = -pivotRatios e 2 y hy j := by
  let φ := ambientEval (e ⁻¹ᵁ U K 2) y.toMul hy
  have hz : x ≫ (vectorOpenStandard A e 2).hom = chartPull φ := by
    apply standardMap_cancel A e 2
    rw [Category.assoc,vectorOpenStandard_map,hp]
    unfold φ
    rw [chartPoint_eq]
  let R := Γ(A.variety.left,e ⁻¹ᵁ U K 2)
  let a : R := e.app (U K 2) (sectionEquiv K 2 (ratio K 2 j))
  rw [map_neg]
  apply congrArg Neg.neg
  change ev (x ≫ (vectorOpenStandard A e 2).hom) ((Scheme.ΓSpecIso (.of R)).inv a) = φ a
  rw [hz,ev_apply]
  have hc := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom φ.toRingHom)) ((Scheme.ΓSpecIso (.of R)).inv a)
  exact hc.trans (congrArg φ (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).inv_hom_id a))

theorem actualAffineRatioEq {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (j : Fin 3) :
    actualAffinePivotRatio e j = (e ⁻¹ᵁ U K 2).topIso.inv (hyperplaneEq e 2 j) := by
  let O := e ⁻¹ᵁ U K 2
  let a := hyperplaneEq e 2 j
  change ((affine_U K 2).preimage e).isoSpec.hom.appTop
    ((Scheme.ΓSpecIso (.of Γ(A.variety.left,O))).inv a) = O.topIso.inv a
  unfold IsAffineOpen.isoSpec
  simp only [Iso.trans_hom,Scheme.Hom.comp_appTop]
  change ((Spec.map O.topIso.inv).appTop ≫ O.toScheme.toSpecΓ.appTop)
    ((Scheme.ΓSpecIso (.of Γ(A.variety.left,O))).inv a) = O.topIso.inv a
  rw [Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality]
  exact congrArg O.topIso.inv (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso (.of Γ(A.variety.left,O))).inv_hom_id a)

#print axioms actualAffineRatioEq
end Q484.HeightFull

