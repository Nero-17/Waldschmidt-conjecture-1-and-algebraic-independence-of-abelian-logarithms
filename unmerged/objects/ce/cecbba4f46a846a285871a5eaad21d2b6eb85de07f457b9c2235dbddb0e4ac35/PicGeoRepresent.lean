import Q484.HeightFull.PicGeoApply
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
def PicGeoRepresent (x : BK)
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left)
    (vec : ∀ a : E, (ℂ →ₗ[ℂ] ℂ) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    : Prop :=
    ∀ (V Z : C.variety.left.Opens) (s t : E → ℂ)
      (f : Γ((vectorOpen C V).left, ⊤)) (g : Γ((vectorOpen C Z).left, ⊤))
      (hf : ∀ x y, x * f = y * f → x = y) (hg : ∀ x y, x * g = y * g → x = y),
      PicGeoValid e b V s f → PicGeoValid e b Z t g →
      ∀ (U : C.variety.left.Opens) (h : U ≤ V) (k : U ≤ ((pointTranslation x).left ⁻¹ᵁ Z)),
      let P := picGeoPullLine (vectorOpenLE C h).left f hf
      let Q := picGeoPullLine (picGeoTranslated (pointTranslation x).left U Z k) g hg
      let r := restrictPoints C.variety (fieldPointArrow K ℂ) x
      ∃ R : PicGeoHom (pullback.snd L.hom U.ι) P Q,
    ((R.rep (𝟙 U.toScheme) 0).val ≫ pullback.fst L.hom U.ι = U.ι ≫ zero) ∧
    (∀ a : E, ∀ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U,
      let f := (vectorOpenPoint C U a h).left
      ∃ source : P.M f → ℂ, ∃ target : Q.M f → ℂ,
        source ((P.b f).symm 1) = s a ∧
        target ((Q.b f).symm 1) = t (a+r) ∧
        ∀ (u : P.M f →ₗ[Γ(Spec (.of ℂ), ⊤)] Q.M f) (g : ℂ →ₗ[ℂ] ℂ),
          (R.rep f u).val ≫ pullback.fst L.hom U.ι = (vec a g).val →
          ∀ v, g (source v) = target (u v))
end Q484.HeightFull
