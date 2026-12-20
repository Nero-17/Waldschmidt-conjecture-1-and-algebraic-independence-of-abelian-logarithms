import Q484.HeightFull.PicIdealFamily
import Q484.HeightFull.PicGeoTransitionOn
import Q484.HeightFull.PicGeoAway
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
variable (regular : ∀ V : C.variety.left.Opens, ∀ h : V ≤ actionPolarOpen e b,
      (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V →
      IsDomain Γ((vectorOpen C V).left, ⊤) ∧
      (vectorOpenLE C h).left.appTop (actionPolarParam e b) ≠ 0)


include regular rep in
theorem picIdealFamilyActual :
    ConnectedSpace ↥(CategoryTheory.Limits.pullback C.variety.hom
      (fieldSpecMap K (AlgebraicClosure K)) : Scheme) ∧
    ∃ r : ∀ i j : PicGeoIdeal e b, Γ((vectorOpen C (i.V ⊓ j.V)).left, ⊤)ˣ,
      ∀ i j : PicGeoIdeal e b,
      (vectorOpenLE C (show i.V ⊓ j.V ≤ j.V from inf_le_right)).left.appTop j.f =
        (vectorOpenLE C (show i.V ⊓ j.V ≤ i.V from inf_le_left)).left.appTop i.f * (r i j).val ∧
      ∀ (a : E) (ha : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ i.V ⊓ j.V),
        j.s a = i.s a * ev (vectorOpenPoint C _ a ha) (r i j).val := by
  refine ⟨C.connected,?_⟩
  have he (i j : PicGeoIdeal e b) :=
    picGeoTransitionOn e b regular i.hs j.hs
      (show i.V ⊓ j.V ≤ i.V from inf_le_left) inf_le_right
      (picGeoTransitionMeet (C:=C) (picGeoTransitionCover e b i.hs)
        (picGeoTransitionCover e b j.hs))
      (fun hf h ha => picGeoAwayUnit e b u rep hf h ha)
  choose r hr using fun i j => (he i j).exists
  refine ⟨fun i j => (hr i j).1.unit,fun i j => ⟨(hr i j).2,?_⟩⟩
  exact picGeoTransitionEval e b regular i.hs j.hs inf_le_left inf_le_right (hr i j).2

include regular rep in
theorem picIdealFamilyTriple
    (r : ∀ i j : PicGeoIdeal e b, Γ((vectorOpen C (i.V ⊓ j.V)).left, ⊤)ˣ)
    (hr : ∀ i j : PicGeoIdeal e b, (vectorOpenLE C (show i.V ⊓ j.V ≤ j.V from inf_le_right)).left.appTop j.f =
        (vectorOpenLE C (show i.V ⊓ j.V ≤ i.V from inf_le_left)).left.appTop i.f * (r i j).val)
    (i j k : PicGeoIdeal e b) :
    let D := (i.V ⊓ j.V) ⊓ k.V
    let ij : D ≤ i.V ⊓ j.V := inf_le_left
    let jk : D ≤ j.V ⊓ k.V := le_inf (ij.trans inf_le_right) inf_le_right
    let ik : D ≤ i.V ⊓ k.V := le_inf (ij.trans inf_le_left) inf_le_right
    picGeoGlueUnit (vectorOpenLE C ij).left (r i j) *
      picGeoGlueUnit (vectorOpenLE C jk).left (r j k) =
      picGeoGlueUnit (vectorOpenLE C ik).left (r i k) := by
  intro D ij jk ik
  have hd := picGeoTransitionMeet (C:=C)
    (picGeoTransitionMeet (C:=C) (picGeoTransitionCover e b i.hs)
      (picGeoTransitionCover e b j.hs)) (picGeoTransitionCover e b k.hs)
  have h (x y : PicGeoIdeal e b) (hxy : D ≤ x.V ⊓ y.V) :=
    picGeoTransitionRestrict (C:=C) (show x.V ⊓ y.V ≤ x.V from inf_le_left)
      inf_le_right hxy (f:=x.f) (g:=y.f) (u:=(r x y).val) ⟨(r x y).isUnit,hr x y⟩
  apply Units.ext
  exact picGeoTransitionCocycle
    (picGeoTransitionOn e b regular i.hs k.hs (ik.trans inf_le_left) (ik.trans inf_le_right)
      hd (fun hf h ha => picGeoAwayUnit e b u rep hf h ha))
    (h i j ij) (h j k jk) (h i k ik)
#print axioms picIdealFamilyTriple

theorem picIdealFamilyCocycle {R : Type*} [CommRing R] (a b c d f g : Rˣ)
    (src : a * b = c) (tgt : d * f = g) :
    (a / d) * (b / f) = c / g := by
  rw [← src, ← tgt, div_mul_div_comm]

#print axioms picIdealFamilyActual
#print axioms picIdealFamilyCocycle
end Q484.HeightFull


