import Q484.HeightFull.ActualUUUSlope
import Q484.HeightFull.ActualComplexTestCoordinates
import Q484.HeightFull.ActualPolarLawVVVShared
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : C.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)

open ActualVectorAtlas
open CategoryTheory.Limits CartesianMonoidalCategory
set_option quotPrecheck false
local notation "σ" => C.variety.hom
local notation "F₁" => pullback.fst σ σ
local notation "F₂" => pullback.snd σ σ
local notation "μ₀" => (fst C.variety C.variety * snd C.variety C.variety).left
include rep in
theorem actualVVVSample [IrreducibleSpace C.variety.left]
    (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b) :
    let O := (e ⁻¹ᵁ U K 2) ⊓ actionPolarOpen e b
    let s := actionPolarParam e b
    let W := (vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2)
    let param := polarCoordinate (V:=actionPolarOpen e b) s
    let aux := polarCoordinate (V:=actionPolarOpen e b) W
    ∀ v : Spec (.of ℂ) ⟶ pullback σ σ, actualUUUTest (A:=C) O F₁ F₂ v →
      ∃ x y X Y : ℂ,
      x ≠ X ∧ y ≠ 0 ∧ Y ≠ 0 ∧ -x/y ≠ 0 ∧ -X/Y ≠ 0 ∧
      param (v ≫ F₁) = -x/y ∧ param (v ≫ F₂) = -X/Y ∧
      aux (v ≫ F₁) = -1/y ∧ aux (v ≫ F₂) = -1/Y ∧
      param (v ≫ μ₀) ≠ 0 ∧ actualUUUSlope (A:=C) O F₁ F₂ u v = (y-Y)/(x-X) := by
  intro O s W param aux v ht
  obtain ⟨P,Q,hp,hq,hP,hQ,hS,hD⟩ := ht
  have hs : v ≫ μ₀ = (P+Q).toMul.left := by
    have hh : v = (lift P.toMul Q.toMul).left := by
      apply pullback.hom_ext
      · exact hp.trans (congrArg CommaMorphism.left (lift_fst P.toMul Q.toMul)).symm
      · exact hq.trans (congrArg CommaMorphism.left (lift_snd P.toMul Q.toMul)).symm
    rw [hh]
    have he : lift P.toMul Q.toMul ≫ (fst C.variety C.variety * snd C.variety C.variety) =
        (P+Q).toMul := by rw [MonObj.comp_mul,lift_fst,lift_snd]; rfl
    exact congrArg CommaMorphism.left he
  obtain ⟨_,ny,ni,_,hi,hw⟩ := actualComplexTestCoordinates e b u rep hb P hP
  obtain ⟨_,nY,nj,_,hj,hv⟩ := actualComplexTestCoordinates e b u rep hb Q hQ
  have nz := (actualComplexTestCoordinates e b u rep hb (P+Q) hS).2.2.1
  have nm := actualUUUSlope_on O F₁ F₂ u v ⟨P,Q,hp,hq,hP,hQ,hS,hD⟩ P Q hp hq
  rw [hp,hq,hs]
  rw [hi] at ni
  rw [hj] at nj
  exact ⟨_,_,_,_,actualUUUHorizontal e u rep P Q hP.1 hQ.1 hS.1 hD.1,
    ny,nY,ni,nj,hi,hj,hw,hv,nz,nm⟩

#print axioms actualVVVSample
end Q484.HeightFull
