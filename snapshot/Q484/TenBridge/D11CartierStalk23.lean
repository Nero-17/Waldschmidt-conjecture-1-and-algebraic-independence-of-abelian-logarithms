import Q484.TenBridge.D11CartierRegular23
import Q484.TenBridge.D11Chart

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
namespace Q484.TenBridge
noncomputable section
attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm chartAlgebra

private theorem d11LocalCancel23 {A B : Type*} [CommRing A] [CommRing B]
    (M : Submonoid A) [Algebra A B] [IsLocalization M B]
    (e : D11Ring ≃+* A) (z : B) (hz : algebraMap A B (e (d11Var 0)) * z = 0) :
    z = 0 := by
  obtain ⟨⟨a,s⟩,ha⟩ := IsLocalization.surj M z
  have h : algebraMap A B (e (d11Var 0) * a) = 0 := by
    rw [map_mul, ← ha, ← mul_assoc, hz, zero_mul]
  obtain ⟨r,hr⟩ := (IsLocalization.map_eq_zero_iff M B _).mp h
  have hmul : e (d11Var 0) * (r.val * a) = 0 := by
    rw [mul_left_comm]
    exact hr
  have hzero : r.val * a = 0 := by
    apply e.symm.injective
    rw [map_zero]
    apply d11OriginRegular23
    simpa only [map_mul, e.symm_apply_apply, map_zero] using congrArg e.symm hmul
  have hmap := (IsLocalization.map_eq_zero_iff M B a).mpr ⟨r,hzero⟩
  have hs : z * algebraMap A B s.val = 0 := ha.trans hmap
  obtain ⟨u,hu⟩ := IsLocalization.map_units B s
  rw [← hu] at hs
  simpa [mul_assoc] using congrArg (fun b : B => b * (↑(u⁻¹) : B)) hs

variable (E : AbelianVariety ℚ) (C : RegularChart E.variety E.origin (Fin 1))
local notation "CGerm" => E.variety.left.presheaf.germ C.U (pointSupport E.variety E.origin) C.he

set_option maxHeartbeats 2400000 in
theorem d11ChartStalk23 (e : D11Ring ≃ₐ[ℚ] Γ(E.variety.left, C.U))
    (hU : IsAffineOpen C.U)
    (hz : ∀ i, chartEvaluation C E.origin C.he (e (d11Var i)) = 0) :
    Module.finrank ℚ (lieSpace E.variety E.origin) = 1 ∧
    (CGerm (e (d11Var 0)) ∣ CGerm (e (d11Var 1))) ∧
    ∀ z : Lie.localRing E.variety E.origin, CGerm (e (d11Var 0)) * z = 0 → z = 0 := by
  refine ⟨d11ChartDimension E C e hU hz, ?_, ?_⟩
  · have h : d11Var 1 ∈ Ideal.span ({d11Var 0} : Set D11Ring) := by
      rw [← d11OriginPrincipal23]
      exact Ideal.subset_span (by simp)
    exact map_dvd (CGerm).hom (map_dvd e (Ideal.mem_span_singleton.mp h))
  · let x : C.U := ⟨pointSupport E.variety E.origin, C.he⟩
    letI : Algebra Γ(E.variety.left, C.U) (Lie.localRing E.variety E.origin) :=
      TopCat.Presheaf.algebra_section_stalk E.variety.left.presheaf x
    let M := (hU.primeIdealOf x).asIdeal.primeCompl
    letI : IsLocalization M (Lie.localRing E.variety E.origin) := hU.isLocalization_stalk x
    intro z h
    exact d11LocalCancel23 M e.toRingEquiv z h

#print axioms d11ChartStalk23
end
end Q484.TenBridge
