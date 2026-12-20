import Q484.HeightFull.PicGeoPair
import Q484.HeightFull.PicGeoCover
import Q484.HeightFull.PicGeoAway
import Q484.HeightFull.ActionPolarHomCongr
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))

section
variable (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (a b : K)
    (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a b))

include he image in
theorem picGeoPairCover
    (origin : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b)
    (regular : ∀ V : C.variety.left.Opens, ∀ h : V ≤ actionPolarOpen e b,
      (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V →
      IsDomain Γ((vectorOpen C V).left, ⊤) ∧
      (vectorOpenLE C h).left.appTop (actionPolarParam e b) ≠ 0) (x : BK) (y : C.variety.left) :
    ∃ i : PicGeoPair e b x, y ∈ i.W := by
  obtain ⟨V,Z,s,t,f,g,hv,hz,_,_,hs,ht,hf,hg⟩ := picGeoCoverPair e a b he image origin regular x y
  exact ⟨⟨V,Z,s,t,f,g,hf,hg,hs,ht,V ⊓ ((pointTranslation x).left ⁻¹ᵁ Z),
    inf_le_left,inf_le_right⟩,⟨hv,hz⟩⟩
end

variable (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)

variable {W : WeierstrassCurve.Affine ℂ} [W.IsElliptic]
    (u : C.pointsOver ℂ ≃+ W.Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)

include rep in
theorem picGeoValidNe {V : C.variety.left.Opens} {s : E → ℂ}
    {f : Γ((vectorOpen C V).left, ⊤)} (hf : PicGeoValid e b V s f)
    (a : E) (ha : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V) : s a ≠ 0 := by
  by_cases hn : a = 0
  · subst a
    rcases hf.2 with ⟨h,_⟩ | ⟨_,_,ho,v,hv,_,hz⟩
    · rw [h] at ha
      have hne := (actionPolarAwayMem C 0 0).mp ha
      rw [map_zero] at hne
      exact (hne rfl).elim
    · rw [hz]
      exact (hv.map (ev (vectorOpenPoint C _ 0 ho))).ne_zero
  rw [hf.1 a hn ha]
  exact picGeoAwayNe e b u rep hf a ha hn

include rep in
theorem picGeoPairNe (x : BK) (i : PicGeoPair e b x) (a : E)
    (ha : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ i.W) :
    i.s a ≠ 0 ∧ i.t (a + restrictPoints C.variety (fieldPointArrow K ℂ) x) ≠ 0 :=
  ⟨picGeoValidNe e b u rep i.hs a (i.h ha),
    picGeoValidNe e b u rep i.ht _ (actionPolarTranslationMem x i.Z a (i.k ha))⟩

#print axioms picGeoPairCover
#print axioms picGeoValidNe
#print axioms picGeoPairNe
end Q484.HeightFull

