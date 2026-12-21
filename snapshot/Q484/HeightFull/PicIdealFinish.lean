import Q484.HeightFull.PicGeoRepresent
import Q484.HeightFull.PicGeoBundle
import Q484.HeightFull.PicIdealDense
import Q484.HeightFull.PicIdealExtension
import Q484.HeightFull.RankStopWaveFinishTorPic

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
open Q484.Signed Q484.HeightGrid Q484.Crystal Q484.HeightFull.MarkedArchClassical
attribute [local instance] sectionAlgebra Q484.JointCrystal.WindowTorus.group
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

/-- The total space, the zero section and the identifications of its fibres
are shared between the representation of Hom and the punctured extension. -/
def PicIdealRealization {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K) (x : C.points) : Prop :=
    ∃ (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left) (_ : IsClosedImmersion zero)
      (vec : ∀ a : C.pointsOver ℂ, (ℂ →ₗ[ℂ] ℂ) ≃
        {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left}),
      (∀ a, (vec a 0).val = a.toMul.left ≫ zero) ∧
      PicGeoRepresent e b x L zero vec ∧ PicIdealMilne (C:=C) L zero vec

theorem picIdealFinish (g₂ g₃ : K)
    (realize : ∀ [(markedShort g₂ g₃).IsElliptic] {C : AbelianVariety K}
      (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e],
      e ≫ projection (Fin 3) K = C.variety.hom →
      Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) →
      letI := markedArchElliptic g₂ g₃
      ∀ u : C.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point,
      (∀ y : C.pointsOver ℂ,
        ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
        tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
        ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
          ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j) →
      ∀ x : C.points, x ≠ 0 →
      (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e (markedShort g₂ g₃).a₆ →
      (∀ V : C.variety.left.Opens, ∀ h : V ≤ actionPolarOpen e (markedShort g₂ g₃).a₆,
        (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V →
        IsDomain Γ((vectorOpen C V).left, ⊤) ∧
        (vectorOpenLE C h).left.appTop (actionPolarParam e (markedShort g₂ g₃).a₆) ≠ 0) →
      PicIdealRealization e (markedShort g₂ g₃).a₆ x) :
    RankStopPicSource K g₂ g₃ := by
  intro elliptic C e closed he image
  letI := markedArchElliptic g₂ g₃
  intro u rep x hx
  obtain ⟨origin,regular⟩ := picIdealDense (e:=e) x hx (markedShort g₂ g₃).a₆ u rep
    (by simp [markedShort]) (by simp [markedShort])
  obtain ⟨L,zero,hzero,vec,zeroEq,represent,milne⟩ :=
    realize e he image u rep x hx origin regular
  letI := hzero
  exact picIdealExtension e x _ _ he image origin regular L zero vec zeroEq
    (picGeoBundleHom e _ x regular L zero vec represent) milne

#print axioms picIdealFinish
end Q484.HeightFull
