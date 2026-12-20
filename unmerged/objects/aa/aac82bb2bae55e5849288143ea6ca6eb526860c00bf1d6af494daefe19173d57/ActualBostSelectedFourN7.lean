import Q484.HeightFull.ActualBostSelectedDimN7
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

theorem actualBostSelectedFourN7 (plane : PicMilnePlane g₂ g₃) (τ : K →+* ℂ) :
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
          W.a₄ = algebraMap K ℂ (markedShort g₂ g₃).a₄ ∧
          W.a₆ = algebraMap K ℂ (markedShort g₂ g₃).a₆ ∧
          ∃ (_ : W.IsElliptic) (u : A.pointsOver ℂ ≃+ W.Point), ∀ y : A.pointsOver ℂ,
            ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
              ∃ (j : Fin 3) (hj : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) j),
                ∀ k, P.val k = P.val j * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) j hj k := by
  obtain ⟨jin, origin, law, A, i, e, ih, ii, closed, hi, image, he, org, dim, selected⟩ :=
    actualBostSelectedDimN7 g₂ g₃ plane τ
  refine ⟨jin, origin, law, A, i, e, ih, ii, closed, hi, image, he, org, dim, ?_⟩
  intro σ
  letI := σ.toAlgebra
  have hfour : (markedShort (σ g₂) (σ g₃)).a₄ =
      algebraMap K ℂ (markedShort g₂ g₃).a₄ := by
    simp [markedShort, RingHom.algebraMap_toAlgebra, map_ofNat]
  exact ⟨hfour, selected σ⟩

#print axioms actualBostSelectedFourN7
end Q484.HeightFull
