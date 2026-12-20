import Q484.CrystalFull.TransportStandardEmbedding
namespace Q484.Crystal
universe u
variable {k K A X : Type u} [Field k] [Field K] [Algebra k K] [CommRing A] [CommRing X]
  [Algebra k A] [Algebra k X] [Algebra A X] [IsScalarTower k A X]
set_option maxHeartbeats 1800000
theorem transport_vertical_lift {B : Type u} [CommRing B] [Algebra k B] (d : A)
    [IsLocalization.Away d X] (i : A →ₐ[k] B) (h : IsUnit (i d)) :
    ∃ F : X →ₐ[k] B, ∀ a, F (algebraMap A X a) = i a := by
  have hu : IsUnit (i.toRingHom d) := h
  let f : X →+* B := IsLocalization.Away.lift d hu
  have e (a : A) : f (algebraMap A X a) = i a := IsLocalization.Away.lift_eq d hu a
  refine ⟨⟨f,fun a => ?_⟩,e⟩
  change f (algebraMap k X a) = _
  rw [IsScalarTower.algebraMap_apply k A X,e,i.commutes]

theorem transport_vertical_local (R : Subalgebra k K) (i : A ≃ₐ[k] R) (d : A)
    (nd : (i d).val ≠ 0) [IsLocalization.Away d X] :
    ∃ F : X →ₐ[k] K, Function.Injective F ∧ (∀ a, F (algebraMap A X a) = (i a).val) ∧
      transportOpen R (i d).val ≤ F.range := by
  obtain ⟨F,e⟩ := transport_vertical_lift (X:=X) d (R.val.comp i.toAlgHom) (isUnit_iff_ne_zero.mpr nd)
  change ∀ a, F (algebraMap A X a) = (i a).val at e
  refine ⟨F,?_,e,sup_le ?_ ?_⟩
  · apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    obtain ⟨⟨p,s⟩,hs⟩ := IsLocalization.surj (Submonoid.powers d) x
    change x * algebraMap A X s.val = algebraMap A X p at hs
    have eq := congrArg F hs
    rw [map_mul,hx,zero_mul,e] at eq
    have hp : p = 0 := i.injective (by rw [map_zero]; exact Subtype.ext eq.symm)
    rw [hp,map_zero] at hs
    exact (IsLocalization.map_units X s).mul_left_inj.mp (by rw [hs,zero_mul])
  · intro y hy
    exact ⟨algebraMap A X (i.symm ⟨y,hy⟩),by change F _ = y; rw [e,i.apply_symm_apply]⟩
  · apply Algebra.adjoin_le
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp (IsLocalization.Away.algebraMap_isUnit d (S:=X))
    have eq := congrArg F hz
    rw [map_mul,e,map_one] at eq
    exact ⟨z,eq_inv_of_mul_eq_one_right eq⟩
#print axioms transport_vertical_local
end Q484.Crystal
