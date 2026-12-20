import Q484.HeightFull.N7LocalAffineBoundary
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
theorem n7LocalGenerator {F : Type} [Field F] [Algebra L₀ F] (U V : A.variety.left.Opens) (cov : U ⊔ V = ⊤)
    (hU : IsAffine U.toScheme) (hV : IsAffine V.toScheme)
    (chart :
      let P := (p₀).left ⁻¹ᵁ U
      let Q := (p₀).left ⁻¹ᵁ V
      let a := bostBaseOpenLE X₀ (inf_le_left (a := P) (b := Q))
      let b := bostBaseOpenLE X₀ (inf_le_right (a := P) (b := Q))
      let W := bostBaseOpen X₀ (P ⊓ Q)
      let σ := a ≫ bostBaseOpenMap X₀ P ≫ actualArrowSecond L₀ A.variety
      ∃ (R : Subalgebra L₀ F) (s x y : F) (a₄ a₆ : L₀) (j : Γ(W.left,⊤) →+* F),
        y^2 = x^3 + algebraMap L₀ F a₄ * x + algebraMap L₀ F a₆ ∧
        s*y = -x ∧ x ≠ 0 ∧ s ≠ 0 ∧ s ∈ R ∧ x⁻¹ ∈ R ∧
        (∀ r ∈ R, ∃ c : L₀, ∃ t ∈ R, r = algebraMap L₀ F c + s*t) ∧
        (∀ c, j (σ.left.appTop ((Scheme.ΓSpecIso (.of L₀)).inv c)) = algebraMap L₀ F c) ∧
        (∀ f : MvPolynomial (Fin 2) L₀, ∃ h, j (a.left.appTop h) = aeval ![x,-y] f) ∧
        (∀ f, j f ∈ R → ∃ k, b.left.appTop k = f) ∧
        (∀ f, ∃ n : ℕ, s^n * j f ∈ R) ∧
        ∃ z, j z = s⁻¹) :
    N7AtlasLocalInput A := by
  refine n7LocalAffineBoundary U V cov hU hV ?_
  intro P Q a b W σ
  obtain ⟨R,s,x,y,a₄,a₆,j,curve,param,hx,hs,hsR,hu,res,scalar,aff,reg,finite,z,hz⟩ := chart
  refine ⟨z,fun q => ?_⟩
  obtain ⟨n,hn⟩ := finite q
  obtain ⟨f,c,hc⟩ := vectorShortReduce R s x y a₄ a₆ curve param hx hs hsR hu res n (j q) hn
  obtain ⟨h,hh⟩ := aff f
  let t := σ.left.appTop ((Scheme.ΓSpecIso (.of L₀)).inv c)
  have ht : j t = algebraMap L₀ F c := scalar c
  have hr : j (a.left.appTop h - (q - z * t)) ∈ R := by
    rw [map_sub,map_sub,map_mul,hh,hz,ht]
    convert R.neg_mem hc using 1
    rw [div_eq_mul_inv]
    ring
  obtain ⟨k,hk⟩ := reg _ hr
  exact ⟨c,h,k,by rw [hk,sub_sub_cancel]⟩

#print axioms n7LocalGenerator
end Q484.HeightFull
