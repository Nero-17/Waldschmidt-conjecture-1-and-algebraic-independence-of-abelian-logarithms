import Q484.HeightFull.PicGeoPairCover
import Q484.HeightFull.PicGeoTransitionOn
import Q484.HeightFull.PicGeoTransitionEval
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
variable (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)

variable {W : WeierstrassCurve.Affine ℂ} [W.IsElliptic]
    (u : C.pointsOver ℂ ≃+ W.Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
include rep in
theorem picGeoRatioOn
    (regular : ∀ V : C.variety.left.Opens, ∀ h : V ≤ actionPolarOpen e b,
      (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V →
      IsDomain Γ((vectorOpen C V).left, ⊤) ∧
      (vectorOpenLE C h).left.appTop (actionPolarParam e b) ≠ 0) {V Z : C.variety.left.Opens} {s t : E → ℂ}
    {f : Γ((vectorOpen C V).left, ⊤)} {g : Γ((vectorOpen C Z).left, ⊤)}
    (hs : PicGeoValid e b V s f) (ht : PicGeoValid e b Z t g) :
    ∃ l : Γ((vectorOpen C (V ⊓ Z)).left, ⊤), IsUnit l ∧
      (vectorOpenLE C (show V ⊓ Z ≤ Z from inf_le_right)).left.appTop g =
      (vectorOpenLE C (show V ⊓ Z ≤ V from inf_le_left)).left.appTop f * l ∧
      ∀ (a : E) (ha : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V ⊓ Z),
        t a = s a * ev (vectorOpenPoint C _ a ha) l := by
  have hd := picGeoTransitionMeet (C := C)
    (picGeoTransitionCover e b hs) (picGeoTransitionCover e b ht)
  obtain ⟨l,⟨hl,gl⟩,_⟩ := picGeoTransitionOn e b regular hs ht
    (show V ⊓ Z ≤ V from inf_le_left) inf_le_right hd
    (fun hf h ha => picGeoAwayUnit e b u rep hf h ha)
  exact ⟨l,hl,gl,picGeoTransitionEval e b regular hs ht inf_le_left inf_le_right gl⟩

include rep in
theorem picGeoPairRatio
    (regular : ∀ V : C.variety.left.Opens, ∀ h : V ≤ actionPolarOpen e b,
      (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V →
      IsDomain Γ((vectorOpen C V).left, ⊤) ∧
      (vectorOpenLE C h).left.appTop (actionPolarParam e b) ≠ 0) (x : BK) (i j : PicGeoPair e b x) :
    ∃ (l : Γ((vectorOpen C (i.V ⊓ j.V)).left, ⊤))
      (m : Γ((vectorOpen C (i.Z ⊓ j.Z)).left, ⊤)),
      IsUnit l ∧ IsUnit m ∧
      (vectorOpenLE C (show i.V ⊓ j.V ≤ j.V from inf_le_right)).left.appTop j.f =
      (vectorOpenLE C (show i.V ⊓ j.V ≤ i.V from inf_le_left)).left.appTop i.f * l ∧
      (vectorOpenLE C (show i.Z ⊓ j.Z ≤ j.Z from inf_le_right)).left.appTop j.g =
      (vectorOpenLE C (show i.Z ⊓ j.Z ≤ i.Z from inf_le_left)).left.appTop i.g * m ∧
      ∀ (a : E) (hi : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ i.W)
        (hj : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ j.W),
        j.s a = i.s a * ev (vectorOpenPoint C (i.V ⊓ j.V) a ⟨i.h hi,j.h hj⟩) l ∧
        j.t (a + restrictPoints C.variety (fieldPointArrow K ℂ) x) =
          i.t (a + restrictPoints C.variety (fieldPointArrow K ℂ) x) *
            ev (vectorOpenPoint C (i.Z ⊓ j.Z) (a + restrictPoints C.variety (fieldPointArrow K ℂ) x)
              ⟨actionPolarTranslationMem x i.Z a (i.k hi),
               actionPolarTranslationMem x j.Z a (j.k hj)⟩) m := by
  obtain ⟨l,hl,gl,el⟩ := picGeoRatioOn e b u rep regular i.hs j.hs
  obtain ⟨m,hm,gm,em⟩ := picGeoRatioOn e b u rep regular i.ht j.ht
  refine ⟨l,m,hl,hm,gl,gm,?_⟩
  intro a hi hj
  exact ⟨el a ⟨i.h hi,j.h hj⟩,em _ ⟨actionPolarTranslationMem x i.Z a (i.k hi),
    actionPolarTranslationMem x j.Z a (j.k hj)⟩⟩
#print axioms picGeoPairRatio
end Q484.HeightFull

