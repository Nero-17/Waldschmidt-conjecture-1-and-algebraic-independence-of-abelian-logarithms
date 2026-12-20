import Q484.HeightFull.ActualBostPlaneDimensionN7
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
open scoped CategoryTheory.Obj
open Q484.HeightFull.MarkedArchClassical
open Q484.Height.MarkedProjection Q484.HeightGrid Q484.HeightGrid.Direct
set_option synthInstance.maxSize 8192
local notation "ShortX" => (vectorCubic (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
local notation "ShortEmb" => (vectorCubicEmbedding (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)

theorem actualBostSelectedDimN7 (plane : PicMilnePlane g₂ g₃) (τ : K →+* ℂ) :
    ∃ jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆,
      ActionJinOrigin jin ∧
      ActionArchLaw g₂ g₃ jin ∧
      ∃ (A : AbelianVariety K) (i : jin.X ≅ A.variety) (e : A.variety.left ⟶ space (Fin 3) K),
        IsMonHom i.hom ∧ IsMonHom i.inv ∧ IsClosedImmersion e ∧
        i.hom.left ≫ e = jin.i ∧
        Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) ∧
        e ≫ projection (Fin 3) K = A.variety.hom ∧
        ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left ≫ e) (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3) ∧
        Module.finrank K (lieSpace A.variety A.origin) = 1 ∧
        ∀ σ : K →+* ℂ,
          letI := σ.toAlgebra
          let W := markedShort (σ g₂) (σ g₃)
          W.a₆ = algebraMap K ℂ (markedShort g₂ g₃).a₆ ∧
          ∃ (_ : W.IsElliptic) (u : A.pointsOver ℂ ≃+ W.Point), ∀ y : A.pointsOver ℂ,
            ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
              ∃ (j : Fin 3) (hj : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) j),
                ∀ k, P.val k = P.val j * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) j hj k := by
  letI : Algebra K ℂ := τ.toAlgebra
  obtain ⟨jin,origin,formula⟩ := plane
  obtain ⟨g,c,s,h,i,ih,ii,hi⟩ := actionCubicJin jin
  let A := vectorCubicAbelianClassical (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆ (vectorCubicConnected _ _)
  let e : A.variety.left ⟶ space (Fin 3) K := ShortEmb
  have org : ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ ShortX).left ≫ ShortEmb) (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3) := by
    unfold ActionJinOrigin at origin
    rw [← hi, ← Category.assoc] at origin
    have eq : (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ jin.X).left ≫ i.hom.left =
        (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ ShortX).left :=
      congrArg (fun f : Over.mk (𝟙 (Spec (.of K))) ⟶ ShortX => f.left)
        (show (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ jin.X) ≫ i.hom = 1 by rw [MonObj.one_comp])
    rw [eq] at origin
    exact origin
  have law := actualPolarJinLawN7 g₂ g₃ jin formula
  have dim := actualBostJinDimensionN7 g₂ g₃ jin law τ i ih ii hi
  letI : IsClosedImmersion e := (vectorCubicClosed _ _).1
  have image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) :=
    (vectorCubicClosed _ _).2.2.1
  have he : e ≫ projection (Fin 3) K = A.variety.hom := (vectorCubicClosed _ _).2.1
  exact ⟨jin,origin,law,A,i,e,ih,ii,inferInstance,hi,image,he,org,dim,
    actualPolarJinInputN7 g₂ g₃ (A := A) e he image jin i hi law⟩

#print axioms actualBostSelectedDimN7
end Q484.HeightFull
