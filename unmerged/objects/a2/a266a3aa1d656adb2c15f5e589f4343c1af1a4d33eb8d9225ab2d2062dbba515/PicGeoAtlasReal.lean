import Q484.HeightFull.PicTotalAtlas
import Q484.HeightFull.PicGeoPairChange
import Q484.HeightFull.PicGeoClosedTriv
import Q484.HeightFull.PicGeoTriv
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {C : AbelianVariety K} [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
attribute [local instance] sectionAlgebra

theorem picGeoAtlasReal (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
    (regular : ∀ V : C.variety.left.Opens, ∀ h : V ≤ actionPolarOpen e b,
      (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V →
      IsDomain Γ((vectorOpen C V).left, ⊤) ∧
      (vectorOpenLE C h).left.appTop (actionPolarParam e b) ≠ 0)
    (x : C.points)
    (cover : ∀ y : C.variety.left, ∃ i : PicGeoPair e b x, y ∈ i.W)
    (nz : ∀ i : PicGeoPair e b x, ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ i.W →
      i.s a ≠ 0 ∧ i.t (a + restrictPoints C.variety (fieldPointArrow K ℂ) x) ≠ 0)
    (w : ∀ i j : PicGeoPair e b x, Γ((i.W ⊓ j.W : C.variety.left.Opens).toScheme, ⊤)ˣ)
    (law : ∀ i j k : PicGeoPair e b x, PicGeoUnitTriple i.W j.W k.W (w i j) (w i k) (w j k))
    (ratios : ∀ i j : PicGeoPair e b x,
      ∃ (l : Γ((vectorOpen C (i.V ⊓ j.V)).left, ⊤))
        (m : Γ((vectorOpen C (i.Z ⊓ j.Z)).left, ⊤)), IsUnit l ∧ IsUnit m ∧
        (vectorOpenLE C (show i.V ⊓ j.V ≤ j.V from inf_le_right)).left.appTop j.f =
          (vectorOpenLE C (show i.V ⊓ j.V ≤ i.V from inf_le_left)).left.appTop i.f * l ∧
        (vectorOpenLE C (show i.Z ⊓ j.Z ≤ j.Z from inf_le_right)).left.appTop j.g =
          (vectorOpenLE C (show i.Z ⊓ j.Z ≤ i.Z from inf_le_left)).left.appTop i.g * m ∧
        (w i j).val * (picGeoTranslated (pointTranslation x).left (i.W ⊓ j.W) (i.Z ⊓ j.Z)
          (fun _ h => ⟨i.k h.1,j.k h.2⟩)).appTop m =
          (vectorOpenLE C (inf_le_inf i.h j.h)).left.appTop l) :
    ∃ (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left) (_ : IsClosedImmersion zero)
      (vec : ∀ a : E, (ℂ →ₗ[ℂ] ℂ) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left}),
      (∀ a, (vec a 0).val = a.toMul.left ≫ zero) ∧ PicGeoRepresent e b x L zero vec ∧
      ∃ (inc : ∀ i : PicGeoPair e b x, 𝔸(Unit; i.W.toScheme) ⟶ L.left)
        (H : ∀ i : PicGeoPair e b x, IsPullback (𝔸(Unit; i.W.toScheme) ↘ i.W.toScheme)
          (inc i) i.W.ι L.hom),
        (∀ i : PicGeoPair e b x, i.W.ι ≫ zero =
          homOfVector (𝟙 i.W.toScheme) (fun _ : Unit => 0) ≫ inc i) ∧
        (∀ i j : PicGeoPair e b x, picGeoGlueSwap i.W j.W (w i j) ≫
          picGeoGlueFirst j.W i.W ≫ inc j = picGeoGlueFirst i.W j.W ≫ inc i) ∧
        ∀ (i : PicGeoPair e b x) (a : E) (ha : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ i.W)
          (g : ℂ →ₗ[ℂ] ℂ), g (i.s a) =
            picGeoPointCoord L a i.W ha (picGeoLocalPullback (H i)) (vec a g) *
              i.t (a + restrictPoints C.variety (fieldPointArrow K ℂ) x) := by
  obtain ⟨L,zero,inc,H,hz,glue⟩ := picTotalAtlas (fun i : PicGeoPair e b x => i.W) cover w law
  let T : PicGeoTriv e b x L zero :=
    ⟨fun i => picGeoLocalPullback (H i),fun i => (picGeoLocalPullback_zero (H i)).trans (hz i).symm⟩
  have closed := (picGeoClosedTriv e b T cover).2.2.2
  obtain ⟨vec,zeroEq,represent,normal⟩ := picGeoTrivNormal e b x L zero T cover nz (by
    intro i j a hi hj
    obtain ⟨l,m,hl,hm,gl,gm,hw⟩ := ratios i j
    exact picGeoPairChange e b regular x i j L a hi hj (w i j) (H i) (H j)
      (glue i j) l m hl hm gl gm hw)
  exact ⟨L,zero,closed,vec,zeroEq,represent,inc,H,hz,glue,normal⟩

#print axioms picGeoAtlasReal
end Q484.HeightFull

