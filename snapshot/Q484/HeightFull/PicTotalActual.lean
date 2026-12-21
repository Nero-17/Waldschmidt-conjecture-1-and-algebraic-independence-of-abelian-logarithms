import Q484.HeightFull.PicTotalRatio
import Q484.HeightFull.PicGeoAtlasReal
import Q484.HeightFull.PicGeoPairCover
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
open WeierstrassCurve.Projective
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {C : AbelianVariety K} [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
attribute [local instance] sectionAlgebra

theorem picTotalActual (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (a b : K)
    (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a b))
    (origin : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b)
    (regular : ∀ V : C.variety.left.Opens, ∀ h : V ≤ actionPolarOpen e b,
      (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V →
      IsDomain Γ((vectorOpen C V).left, ⊤) ∧
      (vectorOpenLE C h).left.appTop (actionPolarParam e b) ≠ 0)
    {W : WeierstrassCurve.Affine ℂ} [W.IsElliptic]
    (u : C.pointsOver ℂ ≃+ W.Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (x : C.points) :
    ∃ (r : ∀ i j : PicGeoIdeal e b, Γ((vectorOpen C (i.V ⊓ j.V)).left, ⊤)ˣ),
      (∀ i j : PicGeoIdeal e b,
        (vectorOpenLE C (show i.V ⊓ j.V ≤ j.V from inf_le_right)).left.appTop j.f =
        (vectorOpenLE C (show i.V ⊓ j.V ≤ i.V from inf_le_left)).left.appTop i.f * (r i j).val) ∧
      ∃ (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left) (_ : IsClosedImmersion zero)
        (vec : ∀ a : E, (ℂ →ₗ[ℂ] ℂ) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left}),
        (∀ a, (vec a 0).val = a.toMul.left ≫ zero) ∧ PicGeoRepresent e b x L zero vec ∧
        ∃ (inc : ∀ i : PicGeoPair e b x, 𝔸(Unit; i.W.toScheme) ⟶ L.left)
          (H : ∀ i : PicGeoPair e b x, IsPullback (𝔸(Unit; i.W.toScheme) ↘ i.W.toScheme)
            (inc i) i.W.ι L.hom),
          (∀ i : PicGeoPair e b x, i.W.ι ≫ zero =
            homOfVector (𝟙 i.W.toScheme) (fun _ : Unit => 0) ≫ inc i) ∧
          (∀ i j : PicGeoPair e b x, picGeoGlueSwap i.W j.W (picTotalRatio r i j) ≫
            picGeoGlueFirst j.W i.W ≫ inc j = picGeoGlueFirst i.W j.W ≫ inc i) ∧
          ∀ (i : PicGeoPair e b x) (a : E) (ha : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ i.W)
            (g : ℂ →ₗ[ℂ] ℂ), g (i.s a) =
              picGeoPointCoord L a i.W ha (picGeoLocalPullback (H i)) (vec a g) *
                i.t (a + restrictPoints C.variety (fieldPointArrow K ℂ) x) := by
  obtain ⟨_,r,hr⟩ := picIdealFamilyActual e b u rep regular
  have law (i j k : PicGeoIdeal e b) :
      PicGeoUnitTriple i.V j.V k.V (r i j) (r i k) (r j k) :=
    picTotalLiftLaw i.V j.V k.V _ _ _
      (picIdealFamilyTriple e b u rep regular r (fun i j => (hr i j).1) i j k)
  refine ⟨r,fun i j => (hr i j).1,?_⟩
  refine picGeoAtlasReal e b regular x (picGeoPairCover e a b he image origin regular x)
    (picGeoPairNe e b u rep x) (picTotalRatio r) (picTotalRatioLaw r law) ?_
  intro i j
  let l := r (picTotalSrc i) (picTotalSrc j)
  let m := r (picTotalTgt i) (picTotalTgt j)
  exact ⟨l.val,m.val,l.isUnit,m.isUnit,(hr (picTotalSrc i) (picTotalSrc j)).1,
    (hr (picTotalTgt i) (picTotalTgt j)).1,picTotalRatio_eq r i j⟩

#print axioms picTotalActual
end Q484.HeightFull
