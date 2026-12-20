import Q484.HeightFull.N7LocalGenerator
import Q484.HeightFull.VectorOriginChart
import Q484.HeightFull.VectorShortReduce
import Q484.Projection.TorsorSection

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
local notation "L₀" => AlgebraicClosure K
local notation "X₀" => actualArrowTest L₀ A.variety
local notation "p₀" => actualArrowFirst L₀ A.variety

open MvPolynomial
theorem n7LocalOriginGenerator {F : Type} [Field F] [Algebra L₀ F] (U V : A.variety.left.Opens) (cov : U ⊔ V = ⊤)
    (hU : IsAffine U.toScheme) (hV : IsAffine V.toScheme)
    (chart :
      let P := (p₀).left ⁻¹ᵁ U
      let Q := (p₀).left ⁻¹ᵁ V
      let a := bostBaseOpenLE X₀ (inf_le_left (a := P) (b := Q))
      let b := bostBaseOpenLE X₀ (inf_le_right (a := P) (b := Q))
      let W := bostBaseOpen X₀ (P ⊓ Q)
      let σ := a ≫ bostBaseOpenMap X₀ P ≫ actualArrowSecond L₀ A.variety
      let B := Γ((bostBaseOpen X₀ Q).left,⊤)
      let C := Γ(W.left,⊤)
      ∃ (s w h : F) (a₄ a₆ : L₀) (j : Γ(W.left,⊤) →+* F),
        h = 1 - algebraMap L₀ F a₄ * s * w - algebraMap L₀ F a₆ * w^2 ∧
        w*h = s^3 ∧ h ≠ 0 ∧ s ≠ 0 ∧ Function.Injective j ∧
        (∀ c, j (σ.left.appTop ((Scheme.ΓSpecIso (.of L₀)).inv c)) = algebraMap L₀ F c) ∧
        (∀ f : MvPolynomial (Fin 2) L₀, ∃ v, j (a.left.appTop v) = aeval ![s/w,w⁻¹] f) ∧
        (∀ z, z ∈ Algebra.adjoin L₀ ({s,w,h⁻¹} : Set F) ↔ ∃ f, j (b.left.appTop f) = z) ∧
        ∃ (_ : Algebra B C) (u : B), IsLocalization.Away u C ∧
          (∀ f, algebraMap B C f = b.left.appTop f) ∧ j (b.left.appTop u) = s) :
    N7AtlasLocalInput A := by
  refine n7LocalGenerator (F:=F) U V cov hU hV ?_
  intro P Q a b W σ
  let B := Γ((bostBaseOpen X₀ Q).left,⊤)
  let C := Γ(W.left,⊤)
  obtain ⟨s,w,h,a₄,a₆,j,eqh,eqw,nh,hs,hj,scalar,aff,origin,algBC,u,loc,alg,hu⟩ := chart
  letI : Algebra B C := algBC
  letI : IsLocalization.Away u C := loc
  let R := Algebra.adjoin L₀ ({s,w,h⁻¹} : Set F)
  have hw : w ≠ 0 := by
    intro e
    rw [e,zero_mul] at eqw
    exact pow_ne_zero 3 hs eqw.symm
  have curve : (-w⁻¹)^2 = (s/w)^3 + algebraMap L₀ F a₄ * (s/w) + algebraMap L₀ F a₆ := by
    field_simp
    linear_combination eqw - w * eqh
  have param : s * (-w⁻¹) = -(s/w) := by rw [mul_neg,div_eq_mul_inv]
  have hsR : s ∈ R := Algebra.subset_adjoin (by simp)
  obtain ⟨res,hx⟩ := vectorOriginResidue s w h a₄ a₆ eqh eqw nh
  have inv : (s/w)⁻¹ ∈ R := by rw [inv_div]; exact hx
  have mem (g : B) : j (algebraMap B C g) ∈ R := (origin _).mpr ⟨g,by rw [alg]⟩
  refine ⟨R,s,s/w,-w⁻¹,a₄,a₆,j,curve,param,div_ne_zero hs hw,hs,hsR,inv,res,scalar,
    by rw [neg_neg]; exact aff,?_,vectorOriginFinite R u j s (by rw [alg,hu]) mem,?_⟩
  · intro f hf
    obtain ⟨g,hg⟩ := (origin _).mp hf
    exact ⟨g,hj hg⟩
  · have unit : IsUnit (algebraMap B C u) :=
      IsLocalization.map_units C (⟨u,1,pow_one u⟩ : Submonoid.powers u)
    obtain ⟨v,hv⟩ := unit.exists_right_inv
    refine ⟨v,?_⟩
    apply eq_inv_of_mul_eq_one_left
    have e : j (algebraMap B C u) = s := by rw [alg,hu]
    rw [← e,mul_comm,← map_mul,hv,map_one]

#print axioms n7LocalOriginGenerator
end Q484.HeightFull
