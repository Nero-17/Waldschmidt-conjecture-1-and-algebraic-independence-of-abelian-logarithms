import Q484.Curve.SectionTwelveOne
import Q484.Curve.QuotientArbitrary
import Q484.Geometry.OrbitDense
import Q484.Readout.DenseMap

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module MvPolynomial
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

def sectionEvaluation (B Y : AbelianVariety k) (P : B.points) :
    TensorProduct ℤ ℚ (sectionTwelveOneHom B Y) →ₗ[ℚ] TensorProduct ℤ ℚ Y.points :=
  rationalLift ((rationalTensor Y.points).comp
    ((restrictPoints Y.variety P.toMul).comp (sectionTwelveOneHom B Y).subtype))

theorem sectionEvaluation_apply (B Y : AbelianVariety k) (P : B.points)
    (f : sectionTwelveOneHom B Y) :
    sectionEvaluation B Y P (rationalTensor _ f) =
      rationalTensor Y.points (restrictPoints Y.variety P.toMul f.val) :=
  rationalLift_apply _ f

theorem sectionEvaluation_injective (B Y : AbelianVariety k) (P : B.points)
    (dense : B.cyclicDense P) : Function.Injective (sectionEvaluation B Y P) := by
  apply rationalLift_injective ((restrictPoints Y.variety P.toMul).comp
    (sectionTwelveOneHom B Y).subtype)
  intro f g h
  letI : IsMonHom f.val.toMul := f.property
  letI : IsMonHom g.val.toMul := g.property
  letI := reduced_smooth_scheme B.variety.hom
  change mapPoints B Y f.val.toMul P = mapPoints B Y g.val.toMul P at h
  apply Subtype.ext
  apply Additive.toMul.injective
  apply Q484.Readout.denseMap_ext f.val.toMul g.val.toMul (fun n : ℤ => (n • P).toMul)
    ((B.cyclicDense_iff_denseRange P).mp dense)
  intro n
  apply Additive.ofMul.injective
  change mapPoints B Y f.val.toMul (n • P) = mapPoints B Y g.val.toMul (n • P)
  rw [map_zsmul,map_zsmul,h]

/-- Rational evaluation on actual scheme morphisms, with the graph lift
already cleared by the isogeny in stoll_lift_actual. -/
theorem sectionEvaluation_equiv (B Y : AbelianVariety k) (P : B.points)
    (dense : B.cyclicDense P) (S : Set Y.points)
    (lift : ∀ y ∈ S, ∃ (f : B.variety ⟶ Y.variety) (_ : IsMonHom f) (n : ℕ),
      0 < n ∧ mapPoints B Y f P = n • y) :
    let U := Submodule.span ℚ (rationalTensor Y.points '' S)
    let V := U.comap (sectionEvaluation B Y P)
    ∃ e : V ≃ₗ[ℚ] U, ∀ f : V, (e f).val = sectionEvaluation B Y P f.val := by
  intro U V
  have incl : U ≤ LinearMap.range (sectionEvaluation B Y P) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨f,hf,n,hn,eq⟩ := lift y hy
    let u : sectionTwelveOneHom B Y := ⟨Additive.ofMul f,hf⟩
    have hm : (n : ℚ) • rationalTensor Y.points y ∈
        LinearMap.range (sectionEvaluation B Y P) := by
      refine ⟨rationalTensor _ u,?_⟩
      rw [sectionEvaluation_apply]
      change rationalTensor Y.points (mapPoints B Y f P) = _
      rw [eq,map_nsmul,Nat.cast_smul_eq_nsmul]
    change rationalTensor Y.points y ∈ LinearMap.range (sectionEvaluation B Y P)
    simpa only [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne' : (n : ℚ) ≠ 0)] using
      (LinearMap.range (sectionEvaluation B Y P)).smul_mem (n : ℚ)⁻¹ hm
  let e : V →ₗ[ℚ] U := ((sectionEvaluation B Y P).comp V.subtype).codRestrict U
    (fun f => f.property)
  have bij : Function.Bijective e := by
    constructor
    · intro f g h
      exact Subtype.ext (sectionEvaluation_injective B Y P dense (congrArg Subtype.val h))
    · intro y
      obtain ⟨f,hf⟩ := incl y.property
      exact ⟨⟨f,show sectionEvaluation B Y P f ∈ U from hf.symm ▸ y.property⟩,Subtype.ext hf⟩
  exact ⟨LinearEquiv.ofBijective e bij,fun _ => rfl⟩

end
end Q484.Curve

