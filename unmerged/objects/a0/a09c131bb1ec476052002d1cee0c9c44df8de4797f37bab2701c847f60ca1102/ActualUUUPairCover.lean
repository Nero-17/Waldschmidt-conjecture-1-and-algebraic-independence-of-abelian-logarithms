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
theorem actualUUUPairCover {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : C.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    {L B D : (pullback C.variety.hom C.variety.hom).Opens}
    (f g : L.toScheme ⟶ (e ⁻¹ᵁ U K 2).toScheme)
    (hf : f ≫ (e ⁻¹ᵁ U K 2).ι = L.ι ≫ pullback.fst C.variety.hom C.variety.hom)
    (hg : g ≫ (e ⁻¹ᵁ U K 2).ι = L.ι ≫ pullback.snd C.variety.hom C.variety.hom)
    (sec : ∀ w : Spec (.of ℂ) ⟶ L.toScheme,
        picGeoComplexRing ((w ≫ f).appTop (actualAffinePivotRatio e 0)) ≠
          picGeoComplexRing ((w ≫ g).appTop (actualAffinePivotRatio e 0)) →
        ∃ t : Spec (.of ℂ) ⟶ B.toScheme, t ≫ B.ι = w ≫ L.ι)
    (tan : ∀ w : Spec (.of ℂ) ⟶ L.toScheme,
        picGeoComplexRing ((w ≫ g).appTop (actualAffinePivotRatio e 1)) +
          picGeoComplexRing ((w ≫ f).appTop (actualAffinePivotRatio e 1)) ≠ 0 →
        ∃ t : Spec (.of ℂ) ⟶ D.toScheme, t ≫ D.ι = w ≫ L.ι)
    (P Q : C.pointsOver ℂ) (hs : P + Q ≠ 0)
    (w : Spec (.of ℂ) ⟶ L.toScheme)
    (hw : w ≫ L.ι = (lift P.toMul Q.toMul).left) :
    (lift P.toMul Q.toMul).left (⊥ : PrimeSpectrum ℂ) ∈ B ⊔ D := by
  obtain ⟨x,y,hp,ep,xp,yp⟩ := actualUUURead e u rep f w P (by
    rw [hf,← Category.assoc,hw]
    exact congrArg CommaMorphism.left (lift_fst P.toMul Q.toMul))
  obtain ⟨X,Y,hq,eq,xq,yq⟩ := actualUUURead e u rep g w Q (by
    rw [hg,← Category.assoc,hw]
    exact congrArg CommaMorphism.left (lift_snd P.toMul Q.toMul))
  have hn : u P + u Q ≠ 0 := by
    rw [← map_add]
    exact fun h => hs (u.injective (h.trans (map_zero u).symm))
  rw [ep,eq] at hn
  rw [← hw]
  rcases actualUUUPoint hp hq hn with h | h
  · obtain ⟨t,ht⟩ := sec w (by
      simp only [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,xp,xq]
      exact (sub_ne_zero.mp h).symm)
    rw [← ht]
    exact Or.inl (t (⊥ : PrimeSpectrum ℂ)).property
  · obtain ⟨t,ht⟩ := tan w (by
      simp only [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,yp,yq]
      exact h)
    rw [← ht]
    exact Or.inr (t (⊥ : PrimeSpectrum ℂ)).property

#print axioms actualUUUPairCover
end Q484.HeightFull
