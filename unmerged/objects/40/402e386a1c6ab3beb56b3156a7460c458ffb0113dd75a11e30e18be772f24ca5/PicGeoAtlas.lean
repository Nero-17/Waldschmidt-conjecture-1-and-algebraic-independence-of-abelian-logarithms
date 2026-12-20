import Q484.HeightFull.PicGeoRepresent
import Q484.HeightFull.PicGeoLocal
import Q484.HeightFull.PicGeoFiberEval
import Q484.HeightFull.PicGeoValid
import Q484.HeightFull.PicGeoRegular
import Q484.HeightFull.PicIdealSection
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

variable (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)

local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))
def PicGeoAtlas (x : BK)
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left)
    (vec : ∀ a : E, (ℂ →ₗ[ℂ] ℂ) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    : Prop :=
    ∀ (V Z : C.variety.left.Opens) (s t : E → ℂ)
      (f : Γ((vectorOpen C V).left, ⊤)) (g : Γ((vectorOpen C Z).left, ⊤))
      (hf : ∀ x y, x * f = y * f → x = y) (hg : ∀ x y, x * g = y * g → x = y),
      PicGeoValid e b V s f → PicGeoValid e b Z t g →
      ∀ (U : C.variety.left.Opens) (h : U ≤ V) (k : U ≤ ((pointTranslation x).left ⁻¹ᵁ Z)),
      let r := restrictPoints C.variety (fieldPointArrow K ℂ) x
      ∃ A : PicGeoLocal L.hom U.ι,
        ((A.coord (𝟙 U.toScheme)).symm 0).val = U.ι ≫ zero ∧
        ∀ a : E, ∀ ha : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U,
          ∀ (z : Γ(Spec (.of ℂ), ⊤)) (g : ℂ →ₗ[ℂ] ℂ),
            ((A.coord (vectorOpenPoint C U a ha).left).symm z).val = (vec a g).val →
              g (s a) = picGeoComplexRing z * t (a+r)

theorem picGeoAtlas_represent (x : BK)
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left)
    (vec : ∀ a : E, (ℂ →ₗ[ℂ] ℂ) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    (A : PicGeoAtlas e b x L zero vec) : PicGeoRepresent e b x L zero vec := by
  intro V Z s t f g hf hg hs ht U h k
  let P := picGeoPullLine (vectorOpenLE C h).left f hf
  let Q := picGeoPullLine (picGeoTranslated (pointTranslation x).left U Z k) g hg
  obtain ⟨B,hz,hv⟩ := A V Z s t f g hf hg hs ht U h k
  refine ⟨picGeoLocalHom B P Q,?_,?_⟩
  · rw [picGeoLocalHom_fst,LinearMap.zero_apply,map_zero]
    exact hz
  intro a ha
  let j := (vectorOpenPoint C U a ha).left
  let r := restrictPoints C.variety (fieldPointArrow K ℂ) x
  refine ⟨fun v => picGeoComplexRing (P.b j v) * s a,
    fun v => picGeoComplexRing (Q.b j v) * t (a+r),?_,?_,?_⟩
  · change picGeoComplexRing (P.b j ((P.b j).symm 1)) * s a = s a
    rw [LinearEquiv.apply_symm_apply,map_one,one_mul]
  · change picGeoComplexRing (Q.b j ((Q.b j).symm 1)) * t (a+r) = t (a+r)
    rw [LinearEquiv.apply_symm_apply,map_one,one_mul]
  intro u l he v
  rw [picGeoLocalHom_fst] at he
  exact picGeoFiber_eval picGeoComplexRing (P.b j) (Q.b j) (s a) (t (a+r)) u l
    (hv a ha _ l he) v
#print axioms picGeoAtlas_represent
end Q484.HeightFull

