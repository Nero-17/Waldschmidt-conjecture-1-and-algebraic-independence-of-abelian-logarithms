import Mathlib
namespace Q484.Mixed
variable {R A L : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
    [CommRing A] [Algebra R A] [Module.Finite R A] [Algebra.Etale R A]
    [Field L] [Algebra R L] [Module.IsTorsionFree R L]

/-- The fraction field hypothesis says precisely that every generic element
is a ratio of evaluations. The component itself is selected by the kernel. -/
theorem u11_rad_local (e : A →ₐ[R] L) [IsFractionRing e.range L]
    (w : Ideal (integralClosure R L)) [w.IsPrime] :
    e.range = integralClosure R L ∧
    (∃ g : A →ₐ[R] integralClosure R L, Function.Surjective g ∧
      (∀ x, (g x : L) = e x) ∧ RingHom.ker g = RingHom.ker e) ∧
    Algebra.FormallyEtale R (Localization.AtPrime w) := by
  haveI : Module.Finite R e.range :=
    Module.Finite.of_surjective e.rangeRestrict.toLinearMap e.rangeRestrict_surjective
  haveI : Algebra.FormallyUnramified R e.range :=
    Algebra.FormallyUnramified.of_surjective e.rangeRestrict e.rangeRestrict_surjective
  haveI : IsDedekindDomain e.range := IsDedekindDomain.of_formallyUnramified R e.range
  haveI : IsIntegralClosure e.range R L := IsIntegralClosure.of_isIntegrallyClosed _ _ _
  have he : e.range = integralClosure R L := by
    ext x
    change x ∈ e.range ↔ IsIntegral R x
    rw [IsIntegralClosure.isIntegral_iff (A := e.range)]
    exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩, fun ⟨y,hy⟩ => by rw [← hy]; exact y.property⟩
  refine ⟨he,?_,?_⟩
  · let g := e.codRestrict (integralClosure R L) (fun x => he ▸ e.mem_range_self x)
    refine ⟨g,?_,fun _ => rfl,?_⟩
    · intro y
      have h : (y : L) ∈ e.range := by rw [he]; exact y.property
      obtain ⟨x,hx⟩ := h
      exact ⟨x,Subtype.ext hx⟩
    · ext x
      rw [RingHom.mem_ker, RingHom.mem_ker]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  · haveI : Algebra.FinitePresentation R e.range :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    have het : Algebra.Etale R e.range := Algebra.Etale.of_formallyUnramified_of_flat
    haveI : Algebra.Etale R (integralClosure R L) := he ▸ het
    unfold Localization.AtPrime
    infer_instance
#print axioms u11_rad_local
end Q484.Mixed
