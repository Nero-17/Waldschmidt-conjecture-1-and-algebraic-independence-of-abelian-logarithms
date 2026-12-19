import Q484.HeightFull.ActualUVUShared
import Q484.HeightFull.ActualUUUSlope
import Q484.HeightFull.ActualComplexTestCoordinates
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height ActualVectorAtlas
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
set_option quotPrecheck false
variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : C.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    [IrreducibleSpace C.variety.left]
    (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b)
    {D : Scheme.{0}} {B : D.Opens} {f g : D ⟶ C.variety.left}
local notation "W₀" => (e ⁻¹ᵁ U K 2)
local notation "V₀" => (actionPolarOpen e b)
local notation "O₀" => ((W₀) ⊓ (V₀) : C.variety.left.Opens)
local notation "s₀" => (actionPolarParam e b)
local notation "w₀" => ((vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2))
local notation "ε" => (Scheme.ΓSpecIso (.of ℂ)).hom

include rep hb in
theorem actualVUUTest (c : Correction W₀ V₀ (𝟙 _) f g B)
    (p : B.toScheme ⟶ (V₀).toScheme) (q : B.toScheme ⟶ (W₀).toScheme)
    (r : B.toScheme ⟶ (W₀).toScheme)
    (hf : c.first = .inr p) (hg : c.secondInput = .inl q)
    (law : ∀ (φ : Γ(B.toScheme,⊤) →+* ℂ) (m j : ℂ),
      m*(φ (p.appTop s₀)-φ (q.appTop (actualAffinePivotRatio e 0))*φ (p.appTop w₀)) =
        -1-φ (q.appTop (actualAffinePivotRatio e 1))*φ (p.appTop w₀) →
      φ (p.appTop s₀)*j = 1 → -m-j=φ c.value)
    (sum : D ⟶ C.variety.left) :
    ∀ a : Spec (.of ℂ) ⟶ B.toScheme, actualUUUTest (A:=C) O₀ f g (a ≫ B.ι) →
      ε (a.appTop c.value) =
        -actualUUUSlope (A:=C) O₀ f g u (a ≫ B.ι) +
        polarShift (U:=W₀) (V:=V₀) (.inl r) (polarCoordinate (V:=V₀) s₀ ((a ≫ B.ι) ≫ sum))⁻¹ -
        polarShift c.first (polarCoordinate (V:=V₀) s₀ (((a ≫ B.ι) ≫ f) ≫ 𝟙 _))⁻¹ -
        polarShift c.secondInput (polarCoordinate (V:=V₀) s₀ (((a ≫ B.ι) ≫ g) ≫ 𝟙 _))⁻¹ := by
  refine polarLawVUUShared c p q r hf hg s₀ (p.appTop w₀)
    (q.appTop (actualAffinePivotRatio e 0)) (q.appTop (actualAffinePivotRatio e 1))
    law sum _ _ ?_
  intro a ha
  obtain ⟨P,Q,hP,hQ,hp,hq,hs,hd⟩ := ha
  have ht : actualUUUTest (A:=C) O₀ f g (a ≫ B.ι) := ⟨P,Q,hP,hQ,hp,hq,hs,hd⟩
  have fp := c.first_eq
  have fq := c.second_eq
  simp only [hf,hg,foot,Category.comp_id] at fp fq
  have ep : a ≫ p ≫ (V₀).ι = P.toMul.left := by rw [fp,← Category.assoc,hP]
  have eq : a ≫ q ≫ (W₀).ι = Q.toMul.left := by rw [fq,← Category.assoc,hQ]
  obtain ⟨_,hy,hn,_,es,ew⟩ := actualComplexTestCoordinates e b u rep hb P hp
  obtain ⟨x,y,h,ex,ax,ay⟩ := actualUUURead e u rep q a Q eq
  have read (z : Γ((V₀).toScheme,⊤)) :
      ε (a.appTop (p.appTop z)) = polarCoordinate (V:=V₀) z P.toMul.left := by
    rw [← ep,← Category.assoc,← polarCoordinate_read]
    rfl
  refine ⟨markedX (u P),markedY (u P)/2,markedX (u Q),markedY (u Q)/2,
    actualUUUSlope_on (A:=C) O₀ f g u _ ht P Q hP hQ,
    actualUUUHorizontal e u rep P Q hp.1 hq.1 hs.1 hd.1,hy,?_,(read _).trans es,(read _).trans ew,?_,?_⟩
  · rw [← es]; exact hn
  · rw [ex]; exact ax
  · rw [ex]
    simp only [markedY,mul_div_cancel_left₀ _ (two_ne_zero : (2:ℂ) ≠ 0)]
    exact ay
#print axioms actualVUUTest

include rep hb in
theorem actualUVUTest (c : Correction W₀ V₀ (𝟙 _) f g B)
    (p : B.toScheme ⟶ (W₀).toScheme) (q : B.toScheme ⟶ (V₀).toScheme)
    (r : B.toScheme ⟶ (W₀).toScheme)
    (hf : c.first = .inl p) (hg : c.secondInput = .inr q)
    (law : ∀ (φ : Γ(B.toScheme,⊤) →+* ℂ) (m j : ℂ),
      m*(φ (q.appTop s₀)-φ (p.appTop (actualAffinePivotRatio e 0))*φ (q.appTop w₀)) =
        -1-φ (p.appTop (actualAffinePivotRatio e 1))*φ (q.appTop w₀) →
      φ (q.appTop s₀)*j = 1 → -m-j=φ c.value)
    (sum : D ⟶ C.variety.left) :
    ∀ a : Spec (.of ℂ) ⟶ B.toScheme, actualUUUTest (A:=C) O₀ f g (a ≫ B.ι) →
      ε (a.appTop c.value) =
        -actualUUUSlope (A:=C) O₀ f g u (a ≫ B.ι) +
        polarShift (U:=W₀) (V:=V₀) (.inl r) (polarCoordinate (V:=V₀) s₀ ((a ≫ B.ι) ≫ sum))⁻¹ -
        polarShift c.first (polarCoordinate (V:=V₀) s₀ (((a ≫ B.ι) ≫ f) ≫ 𝟙 _))⁻¹ -
        polarShift c.secondInput (polarCoordinate (V:=V₀) s₀ (((a ≫ B.ι) ≫ g) ≫ 𝟙 _))⁻¹ := by
  refine polarLawUVUShared c p q r hf hg s₀ (q.appTop w₀)
    (p.appTop (actualAffinePivotRatio e 0)) (p.appTop (actualAffinePivotRatio e 1))
    law sum _ _ ?_
  intro a ha
  obtain ⟨P,Q,hP,hQ,hp,hq,hs,hd⟩ := ha
  have ht : actualUUUTest (A:=C) O₀ f g (a ≫ B.ι) := ⟨P,Q,hP,hQ,hp,hq,hs,hd⟩
  have fp := c.first_eq
  have fq := c.second_eq
  simp only [hf,hg,foot,Category.comp_id] at fp fq
  have ep : a ≫ p ≫ (W₀).ι = P.toMul.left := by rw [fp,← Category.assoc,hP]
  have eq : a ≫ q ≫ (V₀).ι = Q.toMul.left := by rw [fq,← Category.assoc,hQ]
  obtain ⟨_,hy,hn,_,es,ew⟩ := actualComplexTestCoordinates e b u rep hb Q hq
  obtain ⟨x,y,h,ex,ax,ay⟩ := actualUUURead e u rep p a P ep
  have read (z : Γ((V₀).toScheme,⊤)) :
      ε (a.appTop (q.appTop z)) = polarCoordinate (V:=V₀) z Q.toMul.left := by
    rw [← eq,← Category.assoc,← polarCoordinate_read]
    rfl
  refine ⟨markedX (u P),markedY (u P)/2,markedX (u Q),markedY (u Q)/2,
    actualUUUSlope_on (A:=C) O₀ f g u _ ht P Q hP hQ,
    actualUUUHorizontal e u rep P Q hp.1 hq.1 hs.1 hd.1,hy,?_,(read _).trans es,(read _).trans ew,?_,?_⟩
  · rw [← es]; exact hn
  · rw [ex]; exact ax
  · rw [ex]
    simp only [markedY,mul_div_cancel_left₀ _ (two_ne_zero : (2:ℂ) ≠ 0)]
    exact ay
#print axioms actualUVUTest
end Q484.HeightFull
