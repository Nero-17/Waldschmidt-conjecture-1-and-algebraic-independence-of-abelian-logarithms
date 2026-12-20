import Q484.CrystalFull.TransportAvoidKernelLocal
namespace Q484.Crystal
universe u
variable {k K A X : Type u} [Field k] [Field K] [Algebra k K] [CommRing A] [CommRing X]
  [Algebra k A] [Algebra k X] [Algebra A X] [IsScalarTower k A X]
set_option maxHeartbeats 1800000
theorem transport_vertical_ext (d : A) [IsLocalization.Away d X] (f g : X →ₐ[k] K)
    (h : ∀ a, f (algebraMap A X a) = g (algebraMap A X a)) : f = g := by
  have e : f.toRingHom = g.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    exact RingHom.ext h
  exact AlgHom.ext (fun x => DFunLike.congr_fun e x)

theorem transport_vertical_restrict (R : Subalgebra k K) (i : A ≃ₐ[k] R) (d : A)
    (nd : (i d).val ≠ 0) [IsLocalization.Away d X] (pull : K →ₐ[k] K)
    (h : R ≤ (transportOpen R (i d).val).comap pull) :
    ∃ (F : X →ₐ[k] K) (l : A →ₐ[k] X), Function.Injective F ∧
      (∀ a, F (algebraMap A X a) = (i a).val) ∧ ∀ a, F (l a) = pull (i a).val := by
  obtain ⟨F,hF,e,r⟩ := transport_vertical_local (X:=X) R i d nd
  let j := transportRangeEquiv F hF F.range rfl
  let p := (pull.comp (R.val.comp i.toAlgHom)).codRestrict F.range (fun a => r (h (i a).property))
  refine ⟨F,j.symm.toAlgHom.comp p,hF,e,fun a => ?_⟩
  exact congrArg Subtype.val (j.apply_symm_apply (p a))
#print axioms transport_vertical_restrict
end Q484.Crystal
