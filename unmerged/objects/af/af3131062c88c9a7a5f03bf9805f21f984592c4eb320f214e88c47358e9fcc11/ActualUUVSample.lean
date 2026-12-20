import Q484.HeightFull.ActualUUUSlope
import Q484.HeightFull.ActualComplexTestCoordinates
import Q484.HeightFull.ActualUUVSharedPoints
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
theorem actualUUVSample [IrreducibleSpace C.variety.left]
    (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b)
    {L : Scheme.{0}} {B : (pullback σ σ).Opens}
    (c : Correction (e ⁻¹ᵁ U K 2) (actionPolarOpen e b) (𝟙 C.variety.left) F₁ F₂ B)
    (p : B.toScheme ⟶ L) (f g : L ⟶ (e ⁻¹ᵁ U K 2).toScheme)
    (h : L ⟶ (actionPolarOpen e b).toScheme)
    (hf : (p ≫ f) ≫ (e ⁻¹ᵁ U K 2).ι = B.ι ≫ F₁)
    (hg : (p ≫ g) ≫ (e ⁻¹ᵁ U K 2).ι = B.ι ≫ F₂)
    (hq : (p ≫ h) ≫ (actionPolarOpen e b).ι = B.ι ≫ μ₀) :
    let O := (e ⁻¹ᵁ U K 2) ⊓ actionPolarOpen e b
    let s := actionPolarParam e b
    let W := (vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2)
    let param := polarCoordinate (V:=actionPolarOpen e b) s
    let x := f.appTop (actualAffinePivotRatio e 0)
    let y := f.appTop (actualAffinePivotRatio e 1)
    (∀ {T : Scheme.{0}} (r : T ⟶ B.toScheme) (φ : Γ(T,⊤) →+* ℂ) (m i j k : ℂ),
      let ψ := φ.comp (r ≫ p).appTop.hom
      m * (ψ (h.appTop s) - ψ x * ψ (h.appTop W)) = 1 - ψ y * ψ (h.appTop W) →
      ψ (h.appTop s) * k = 1 →
      φ (r.appTop c.value) = -m + polarShift
        (Sum.inr (r ≫ p ≫ h) : Input (e ⁻¹ᵁ U K 2) (actionPolarOpen e b) T) k -
        polarShift (restrictInput _ _ r c.first) i -
        polarShift (restrictInput _ _ r c.secondInput) j) →
    ∀ w : Spec (.of ℂ) ⟶ B.toScheme, actualUUUTest (A:=C) O F₁ F₂ (w ≫ B.ι) →
      (Scheme.ΓSpecIso (.of ℂ)).hom (w.appTop c.value) =
        -actualUUUSlope (A:=C) O F₁ F₂ u (w ≫ B.ι) +
        polarShift (U:=e ⁻¹ᵁ U K 2) (V:=actionPolarOpen e b) (.inr (p ≫ h))
          (param ((w ≫ B.ι) ≫ μ₀))⁻¹ -
        polarShift c.first (param (((w ≫ B.ι) ≫ F₁) ≫ 𝟙 C.variety.left))⁻¹ -
        polarShift c.secondInput (param (((w ≫ B.ι) ≫ F₂) ≫ 𝟙 C.variety.left))⁻¹ := by
  intro O s W param x y law
  apply polarLawUUVSharedPoints (E:=C) O F₁ F₂ u c p h μ₀ hq s (h.appTop W) x y
    param (polarCoordinate_read (V:=actionPolarOpen e b) s) law
  intro w P Q hp hq' hP hQ hS hD
  obtain ⟨X,Y,a,hx,ex,ey⟩ := actualUUURead e u rep f (w ≫ p) P (by
    rw [Category.assoc,← Category.assoc p f,hf,← Category.assoc,hp])
  obtain ⟨X',Y',a',hy,_⟩ := actualUUURead e u rep g (w ≫ p) Q (by
    rw [Category.assoc,← Category.assoc p g,hg,← Category.assoc,hq'])
  have ne := actualUUUHorizontal e u rep P Q hP.1 hQ.1 hS.1 hD.1
  rw [hx,hy] at ne
  have pair : w ≫ B.ι = (lift P.toMul Q.toMul).left := by
    apply pullback.hom_ext
    · exact hp.trans (congrArg CommaMorphism.left (lift_fst P.toMul Q.toMul)).symm
    · exact hq'.trans (congrArg CommaMorphism.left (lift_snd P.toMul Q.toMul)).symm
  have sum : ((w ≫ p) ≫ h) ≫ (actionPolarOpen e b).ι = (P+Q).toMul.left := by
    rw [Category.assoc,Category.assoc,← Category.assoc p h,hq,← Category.assoc,pair]
    have he : lift P.toMul Q.toMul ≫ (fst C.variety C.variety * snd C.variety C.variety) =
        (P+Q).toMul := by rw [MonObj.comp_mul,lift_fst,lift_snd]; rfl
    exact congrArg CommaMorphism.left he
  obtain ⟨_,nz,nk,_,es,ew⟩ := actualComplexTestCoordinates e b u rep hb (P+Q) hS
  rw [es] at nk
  refine ⟨X,Y,X',Y',a,a',hx,hy,ne,nz,nk,ex,ey,?_,?_⟩
  · have t := polarCoordinate_read (V:=actionPolarOpen e b) s ((w ≫ p) ≫ h)
    rw [sum] at t
    exact t.trans es
  · have t := polarCoordinate_read (V:=actionPolarOpen e b) W ((w ≫ p) ≫ h)
    rw [sum] at t
    exact t.trans ew

#print axioms actualUUVSample
end Q484.HeightFull
