import Q484.HeightFull.ActualUUUSlope
import Q484.HeightFull.ActualPolarLawShared
import Q484.HeightFull.ActualUUURead
import Q484.HeightFull.ActualUUUOpen
import Q484.HeightFull.ActualAffineCoordinatePivot
import Q484.HeightFull.ActualBostPointValue
import Q484.HeightFull.ActionPolarParam
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open CategoryTheory.Limits CartesianMonoidalCategory
open ActualVectorAtlas
set_option Elab.async false
theorem actualUUUShared {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : C.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (O V : C.variety.left.Opens) (le : O ≤ e ⁻¹ᵁ U K 2)
    {D : Scheme.{0}} (f g sum : D ⟶ C.variety.left)
    {B : D.Opens}
    (c : Correction (e ⁻¹ᵁ U K 2) V (𝟙 C.variety.left) f g B)
    (p q r : B.toScheme ⟶ (e ⁻¹ᵁ U K 2).toScheme)
    (hf : c.first = .inl p) (hg : c.secondInput = .inl q)
    (chord : c.value * (q.appTop (actualAffinePivotRatio e 0) - p.appTop (actualAffinePivotRatio e 0)) =
      p.appTop (actualAffinePivotRatio e 1) - q.appTop (actualAffinePivotRatio e 1))
    (param : (Spec (.of ℂ) ⟶ C.variety.left) → ℂ)
    (w : Spec (.of ℂ) ⟶ B.toScheme) (ht : actualUUUTest (A:=C) O f g (w ≫ B.ι)) :
    (Scheme.ΓSpecIso (.of ℂ)).hom (w.appTop c.value) =
      -actualUUUSlope (A:=C) O f g u (w ≫ B.ι) +
      polarShift (U:=e ⁻¹ᵁ U K 2) (V:=V) (.inl r) (param ((w ≫ B.ι) ≫ sum))⁻¹ -
      polarShift c.first (param (((w ≫ B.ι) ≫ f) ≫ 𝟙 C.variety.left))⁻¹ -
      polarShift c.secondInput (param (((w ≫ B.ι) ≫ g) ≫ 𝟙 C.variety.left))⁻¹ := by
  obtain ⟨P,Q,hp,hq,hP,hQ,hs,hd⟩ := ht
  have hn := actualUUUHorizontal e u rep P Q (le hP) (le hQ) (le hs) (le hd)
  have h₁ := c.first_eq
  have h₂ := c.second_eq
  rw [hf,foot,Category.comp_id] at h₁
  rw [hg,foot,Category.comp_id] at h₂
  obtain ⟨x,y,_,ep,xp,yp⟩ := actualUUURead e u rep p w P (by rw [h₁,← Category.assoc,hp])
  obtain ⟨X,Y,_,eq,xq,yq⟩ := actualUUURead e u rep q w Q (by rw [h₂,← Category.assoc,hq])
  have hm := actualUUUSlope_on (A:=C) O f g u (w ≫ B.ι)
    ⟨P,Q,hp,hq,hP,hQ,hs,hd⟩ P Q hp hq
  rw [ep,eq] at hm hn
  simp only [markedX,markedY] at hm hn
  have H := congrArg (fun t => picGeoComplexRing (w.appTop t)) chord
  simp only [map_mul,map_sub,xp,yp,xq,yq] at H
  simp only [hf,hg,polarShift,add_zero,sub_zero,hm]
  change picGeoComplexRing (w.appTop c.value) = _
  rw [← neg_div]
  apply (eq_div_iff (sub_ne_zero.mpr hn)).mpr
  linear_combination -H

#print axioms actualUUUShared
end Q484.HeightFull
