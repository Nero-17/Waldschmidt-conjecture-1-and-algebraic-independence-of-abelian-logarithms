import Q484.HeightFull.N6DenseShortOrigin
import Q484.HeightFull.ActualPolarJinInputN7
import Q484.Geometry.MonHom

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.Height Q484.Curve Q484.Main Q484.Local
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- Keep the given atlas model and the given Jin model. The inverse of the
embedded comparison preserves multiplication for the atlas group law. -/
theorem n7OriginModelActual {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (g₂ g₃ : K)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (org : ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left ≫ e)
      (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3))
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    (ho : ActionJinOrigin jin) (i : jin.X ≅ A.variety)
    (hi : i.hom.left ≫ e = jin.i) :
    IsMonHom i.inv ∧
      (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety) ≫ i.inv = 1 := by
  have back : i.inv.left ≫ jin.i = e := by
    rw [← hi, ← Category.assoc]
    change (i.inv ≫ i.hom).left ≫ e = e
    rw [i.inv_hom_id]
    exact Category.id_comp _
  have unit := n6SameUnitEnd (A:=A) g₂ g₃ e he image org jin ho i.symm back
  refine ⟨?_,unit⟩
  letI := vectorPlaneProper K
  haveI : IsProper jin.X.hom := by
    rw [← jin.overEq]
    letI := jin.closed
    infer_instance
  letI := jin.integral
  have origin : (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ jin.X) ≫ i.hom = 1 := by
    change (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety) ≫ i.inv = 1 at unit
    rw [← unit, Category.assoc, i.inv_hom_id, Category.comp_id]
  apply isMonHom_of_additive
  intro T x y
  change (x.toMul * y.toMul) ≫ i.inv = (x.toMul ≫ i.inv) * (y.toMul ≫ i.inv)
  apply (cancel_mono i.hom).mp
  have hm := actualBostJinIsoAxes i origin actualRigidAxes T
    (x.toMul ≫ i.inv) (y.toMul ≫ i.inv)
  change ((x.toMul ≫ i.inv) * (y.toMul ≫ i.inv)) ≫ i.hom = _ at hm
  rw [hm]
  simp

#print axioms n7OriginModelActual

open WeierstrassCurve.Projective Q484.JointCrystal Q484.Local Q484.AddSection

theorem n7OriginModelPolarActual {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic]
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (org : ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left ≫ e)
      (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3))
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    (ho : ActionJinOrigin jin) (i : jin.X ≅ A.variety)
    (hi : i.hom.left ≫ e = jin.i)
    (law : ActionArchLaw g₂ g₃ jin) (σ : K →+* ℂ) :
    letI := σ.toAlgebra
    let W := markedShort (σ g₂) (σ g₃)
    W.a₆ = algebraMap K ℂ (markedShort g₂ g₃).a₆ ∧
    ∃ (_ : W.IsElliptic) (u : A.pointsOver ℂ ≃+ W.Point), ∀ y : A.pointsOver ℂ,
      ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
        ∃ (j : Fin 3) (hj : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) j),
          ∀ k, P.val k = P.val j * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) j hj k := by
  letI : IsMonHom i.inv :=
    (n7OriginModelActual (A:=A) g₂ g₃ e he image org jin ho i hi).1
  exact actualPolarJinInputN7 (A:=A) g₂ g₃ e he image jin i hi law σ

#print axioms n7OriginModelPolarActual
end Q484.HeightFull
