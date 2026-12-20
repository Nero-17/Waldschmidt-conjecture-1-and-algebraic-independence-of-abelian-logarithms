import Q484.HeightFull.VectorOriginLift
import Q484.AddChange.Pivot
import Q484.AddSection.Eval
import Q484.HeightFull.ActionPolarParam
import Q484.HeightFull.PicIdealChord
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.Local Q484.AddChange
open Q484.Main Q484.Curve WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]

noncomputable def picIdealRatio (k j : Fin 3) :
    Γ((vectorOpen A (e ⁻¹ᵁ U K k)).left, ⊤) :=
  (vectorOpenStandard A e k).hom.left.appTop
    ((Scheme.ΓSpecIso (.of Γ(A.variety.left,e ⁻¹ᵁ U K k))).inv
      (e.app (U K k) (sectionEquiv K k (ratio K k j))))

theorem picIdealRatioEval (k : Fin 3)
    (x : Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen A (e ⁻¹ᵁ U K k))
    (y : A.pointsOver ℂ) (hp : x ≫ vectorOpenMap A (e ⁻¹ᵁ U K k) = y.toMul)
    (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K k) (j : Fin 3) :
    ev x (-picIdealRatio e k j) = -pivotRatios e k y hy j := by
  let φ := ambientEval (e ⁻¹ᵁ U K k) y.toMul hy
  have hz : x ≫ (vectorOpenStandard A e k).hom = chartPull φ := by
    apply standardMap_cancel A e k
    rw [Category.assoc,vectorOpenStandard_map,hp]
    unfold φ
    rw [chartPoint_eq]
  let R := Γ(A.variety.left,e ⁻¹ᵁ U K k)
  let a : R := e.app (U K k) (sectionEquiv K k (ratio K k j))
  rw [map_neg]
  apply congrArg Neg.neg
  change ev (x ≫ (vectorOpenStandard A e k).hom) ((Scheme.ΓSpecIso (.of R)).inv a) = φ a
  rw [hz,ev_apply]
  have hc := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom φ.toRingHom)) ((Scheme.ΓSpecIso (.of R)).inv a)
  exact hc.trans (congrArg φ (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).inv_hom_id a))

#print axioms picIdealRatioEval

variable {W : WeierstrassCurve.Affine ℂ} [W.IsElliptic]
    (u : A.pointsOver ℂ ≃+ W.Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)

include rep in
theorem picIdealRep (k : Fin 3)
    (x : Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen A (e ⁻¹ᵁ U K k))
    (y : A.pointsOver ℂ) (hp : x ≫ vectorOpenMap A (e ⁻¹ᵁ U K k) = y.toMul) :
    ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧ P.val k ≠ 0 ∧
      ∀ j, P.val j/P.val k = ev x (picIdealRatio e k j) := by
  have hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K k := by
    rw [← hp]
    exact (x.left (⊥ : PrimeSpectrum ℂ)).property
  obtain ⟨P,hP,i,hi,c⟩ := rep y
  have hn : P.val i ≠ 0 := by
    intro h
    apply P.property.1
    funext j
    rw [c j,h,zero_mul]
    rfl
  have hk : P.val k ≠ 0 := by
    rw [c k]
    exact mul_ne_zero hn ((affineCoord_ne (y.toMul.left ≫ e) i hi k).mpr hy)
  refine ⟨P,hP,hk,fun j => ?_⟩
  have hv := picIdealRatioEval e k x y hp hy j
  rw [map_neg,neg_inj] at hv
  rw [hv,div_eq_iff hk,mul_comm]
  unfold pivotRatios
  rw [chartEval e k y.toMul hy]
  change P.val j = P.val k * affineCoord (y.toMul.left ≫ e) k hy j
  rw [c k,mul_assoc,← affineCoord_mul (y.toMul.left ≫ e) i k hi hy j]
  exact c j

#print axioms picIdealRep
end Q484.HeightFull


