import Q484.HeightFull.ActualPolarJinInputN7
import Q484.HeightFull.MarkedOrbitIdentify

namespace Q484.Crystal.NeroFirstCopy
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Curve Q484.Height
open Q484.AddChange Q484.AddGraph Q484.Projection.ProjectiveChart
open Q484.JointCrystal Q484.Local Q484.AddSection Q484.HeightFull Q484.HeightGrid
open scoped CategoryTheory.MonObj Classical
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

theorem pairRealMarkedRep23 {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic] (plane : PicMilnePlane g₂ g₃) :
    ∃ (A : AbelianVariety K) (e : A.variety.left ⟶ space (Fin 3) K),
      IsClosedImmersion e ∧ e ≫ projection (Fin 3) K = A.variety.hom ∧
      Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) ∧
      ∀ (F : Type) [Field F] [CharZero F] [Algebra K F] [Algebra F ℂ] [IsScalarTower K F ℂ],
        ∃ aff : A.pointsOver F ≃+ ((markedShort g₂ g₃).baseChange F).Point,
          ∀ z x y h, aff z = .some x y h →
            ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
              pivotRatios e 2 z hy = ![x,y,1] := by
  obtain ⟨jin,_,formula,A,i,e,_,inv,closed,hi,image,he,_⟩ :=
    actualBostModelEmbeddedN7 g₂ g₃ plane
  letI := inv
  letI := closed
  have law := actualPolarJinLawN7 g₂ g₃ jin formula
  let W := ((markedShort g₂ g₃).baseChange K).baseChange ℂ
  letI : W.IsElliptic := by
    constructor
    simp only [W, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact ((WeierstrassCurve.IsElliptic.isUnit (W := markedShort g₂ g₃)).map
      (algebraMap K K)).map (algebraMap K ℂ)
  have add := actionArchJinLaw (A:=A) jin e i hi W.toProjective (law (algebraMap K ℂ))
  obtain ⟨u,rep⟩ := vectorCubicEquiv (A:=A) (F:=K) e (markedShort g₂ g₃)
    he image rfl rfl rfl add
  refine ⟨A,e,closed,he,image,?_⟩
  intro F _ _ _ _ _
  exact markedOrbitIdentify (A:=A) (F:=F) e g₂ g₃ he image u rep

#print axioms pairRealMarkedRep23
end Q484.Crystal.NeroFirstCopy
