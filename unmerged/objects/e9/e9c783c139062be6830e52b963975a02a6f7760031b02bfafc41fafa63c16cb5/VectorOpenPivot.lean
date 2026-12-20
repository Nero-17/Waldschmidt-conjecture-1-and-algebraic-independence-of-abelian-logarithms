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

noncomputable def vectorOpenPivotRatio (j : Fin 3) :
    Γ((vectorOpen A (e ⁻¹ᵁ U K 1)).left, ⊤) :=
  (vectorOpenStandard A e 1).hom.left.appTop
    ((Scheme.ΓSpecIso (.of Γ(A.variety.left,e ⁻¹ᵁ U K 1))).inv
      (e.app (U K 1) (sectionEquiv K 1 (ratio K 1 j))))

theorem vectorOpenPivot
    (x : Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen A (e ⁻¹ᵁ U K 1))
    (y : A.pointsOver ℂ) (hp : x ≫ vectorOpenMap A (e ⁻¹ᵁ U K 1) = y.toMul)
    (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1) (j : Fin 3) :
    ev x (-vectorOpenPivotRatio e j) = -pivotRatios e 1 y hy j := by
  let φ := ambientEval (e ⁻¹ᵁ U K 1) y.toMul hy
  have hz : x ≫ (vectorOpenStandard A e 1).hom = chartPull φ := by
    apply standardMap_cancel A e 1
    rw [Category.assoc,vectorOpenStandard_map,hp]
    unfold φ
    rw [chartPoint_eq]
  let R := Γ(A.variety.left,e ⁻¹ᵁ U K 1)
  let a : R := e.app (U K 1) (sectionEquiv K 1 (ratio K 1 j))
  rw [map_neg]
  apply congrArg Neg.neg
  change ev (x ≫ (vectorOpenStandard A e 1).hom) ((Scheme.ΓSpecIso (.of R)).inv a) = φ a
  rw [hz,ev_apply]
  have hc := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom φ.toRingHom)) ((Scheme.ΓSpecIso (.of R)).inv a)
  exact hc.trans (congrArg φ (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).inv_hom_id a))

#print axioms vectorOpenPivot
end Q484.HeightFull
