import Q484.HeightFull.VectorOpenField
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

theorem picGeoRegularFrame
    (regular : ∀ V : C.variety.left.Opens, ∀ h : V ≤ actionPolarOpen e b,
      (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V →
      IsDomain Γ((vectorOpen C V).left, ⊤) ∧
      (vectorOpenLE C h).left.appTop (actionPolarParam e b) ≠ 0)
    (W : C.variety.left.Opens) (s : E → ℂ) (hs : picIdealFrame e b W s) :
    ∃ f : Γ((vectorOpen C W).left, ⊤),
      (∀ x y, x * f = y * f → x = y) ∧
      (∀ y : E, y ≠ 0 → ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W,
        s y = ev (vectorOpenPoint C W y hy) f) ∧
      (W = actionPolarAway C 0 ∧ f = 1 ∨
        ∃ hw : W ≤ e ⁻¹ᵁ U K 1,
          Ideal.span ({(vectorOpenLE C hw).left.appTop (vectorOpenPivotRatio e 0),
            (vectorOpenLE C hw).left.appTop (vectorOpenPivotRatio e 2)} :
            Set Γ((vectorOpen C W).left, ⊤)) = Ideal.span ({f} : Set Γ((vectorOpen C W).left, ⊤)) ∧
          ∃ (ho : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W ⊓ actionPolarOpen e b)
            (v : Γ((vectorOpen C (W ⊓ actionPolarOpen e b)).left, ⊤)),
            IsUnit v ∧ (vectorOpenLE C (show W ⊓ actionPolarOpen e b ≤ W from inf_le_left)).left.appTop f =
              (vectorOpenLE C (show W ⊓ actionPolarOpen e b ≤ actionPolarOpen e b from inf_le_right)).left.appTop
                (actionPolarParam e b) * v ∧ s 0 = ev (vectorOpenPoint C _ 0 ho) v) := by
  rcases hs with ⟨h,h'⟩ | ⟨hw,f,ho,v,hf,hv,he,hz,ha⟩
  · exact ⟨1,by simp,fun y _ hy => by rw [h' y hy,map_one],Or.inl ⟨h,rfl⟩⟩
  obtain ⟨domain,hn⟩ := regular _ inf_le_right ho
  letI := domain
  have hne : f ≠ 0 := by
    intro h
    rw [h,map_zero] at he
    exact mul_ne_zero hn hv.ne_zero he.symm
  letI := vectorOpenDomain C W ⟨⟨_,ho.1⟩⟩
  exact ⟨f,fun _ _ h => mul_right_cancel₀ hne h,ha,Or.inr ⟨hw,hf,ho,v,hv,he,hz⟩⟩
#print axioms picGeoRegularFrame
end Q484.HeightFull


