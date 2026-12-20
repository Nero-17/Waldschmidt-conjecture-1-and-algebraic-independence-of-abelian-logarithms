import Q484.HeightFull.ActualBostModelEmbeddedN7
import Q484.HeightFull.N6OriginJinRep
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Curve Q484.Height
open Q484.AddChange Q484.AddGraph Q484.Projection.ProjectiveChart WeierstrassCurve.Projective
open Q484.JointCrystal Q484.Local Q484.AddSection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option maxHeartbeats 7000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
variable {K : Type} [Field K] [NumberField K] (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic]
local notation "WC" => (((markedShort g₂ g₃).baseChange K).baseChange ℂ).toProjective

theorem actualPolarJinLawN7
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    (formula : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ
      ∀ x y : Over.mk (fieldSpecMap K ℂ) ⟶ jin.X,
        ∀ P Q R : ellipticTriple WC,
          Normalized (L := ℂ) (K := K) (I := Fin 3) (x.left ≫ jin.i) P.val →
          Normalized (L := ℂ) (K := K) (I := Fin 3) (y.left ≫ jin.i) Q.val →
          Normalized (L := ℂ) (K := K) (I := Fin 3) ((x*y).left ≫ jin.i) R.val →
          vectorCubicCases (WC).a₄ P.val Q.val R.val) :
    ActionArchLaw g₂ g₃ jin := by
  intro σ
  letI := σ.toAlgebra
  letI := vectorArchShortElliptic g₂ g₃ σ
  change ActionArchJinLaw jin WC
  intro x y P Q R hp hq hr
  have h₁ : (WC).a₁ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have h₂ : (WC).a₂ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have h₃ : (WC).a₃ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  exact vectorCubicLawPoint WC h₁ h₂ h₃ P Q R (formula σ x.toMul y.toMul P Q R hp hq hr)

theorem actualPolarJinInputN7 {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    (i : jin.X ≅ A.variety) [IsMonHom i.inv] (hi : i.hom.left ≫ e = jin.i)
    (law : ActionArchLaw g₂ g₃ jin) (σ : K →+* ℂ) :
    letI := σ.toAlgebra
    let W := markedShort (σ g₂) (σ g₃)
    W.a₆ = algebraMap K ℂ (markedShort g₂ g₃).a₆ ∧
    ∃ (_ : W.IsElliptic) (u : A.pointsOver ℂ ≃+ W.Point), ∀ y : A.pointsOver ℂ,
      ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
        ∃ (j : Fin 3) (hj : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) j),
          ∀ k, P.val k = P.val j * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) j hj k := by
  letI := σ.toAlgebra
  letI := vectorArchShortElliptic g₂ g₃ σ
  let W := ((markedShort g₂ g₃).baseChange K).baseChange ℂ
  have hw : W = markedShort (σ g₂) (σ g₃) := by
    simp [W,markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map,
      RingHom.algebraMap_toAlgebra,map_ofNat]
  have add := actionArchJinLaw (A:=A) jin e i hi W.toProjective (law σ)
  obtain ⟨u,rep⟩ := vectorCubicEquiv (A:=A) (F:=K) e (markedShort g₂ g₃) he image rfl rfl rfl add
  dsimp only
  rw [← hw]
  exact ⟨(IsScalarTower.algebraMap_apply K K ℂ _).symm,inferInstance,u,rep⟩

#print axioms actualPolarJinLawN7
#print axioms actualPolarJinInputN7
end Q484.HeightFull
