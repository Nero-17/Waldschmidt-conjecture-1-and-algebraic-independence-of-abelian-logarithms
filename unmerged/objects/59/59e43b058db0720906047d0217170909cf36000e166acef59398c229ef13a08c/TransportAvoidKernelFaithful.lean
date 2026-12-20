import Q484.CrystalFull.TransportAvoidKernelUnique
namespace Q484.Crystal
universe u
variable {k K A X : Type u} [Field k] [Field K] [Algebra k K] [CommRing A] [CommRing X]
  [Algebra k A] [Algebra k X] [Algebra A X] [IsScalarTower k A X]
theorem transport_vertical_faithful (d : A) [IsLocalization.Away d X]
    (F : X →ₐ[k] K) (h : Function.Injective (F ∘ algebraMap A X)) :
    Function.Injective F := by
  apply (injective_iff_map_eq_zero F).mpr
  intro x hx
  obtain ⟨⟨p,s⟩,hs⟩ := IsLocalization.surj (Submonoid.powers d) x
  change x * algebraMap A X s.val = algebraMap A X p at hs
  have eq := congrArg F hs
  rw [map_mul,hx,zero_mul] at eq
  have hp : p = 0 := h (by simp only [Function.comp_apply,map_zero]; exact eq.symm)
  rw [hp,map_zero] at hs
  exact (IsLocalization.map_units X s).mul_left_inj.mp (by rw [hs,zero_mul])

theorem transport_vertical_both (W : WeierstrassCurve.Affine k)
    (f : pdAffineIntersection W →ₐ[k] K) (hf : Function.Injective f) :
    Function.Injective (f ∘ algebraMap W.CoordinateRing (pdAffineIntersection W)) ∧
    Function.Injective (f ∘ algebraMap (pdInfinityRing W) (pdAffineIntersection W)) := by
  have hy : traceGenericY W ≠ 0 := by
    intro h
    have hz : traceFrobY W = 0 := IsFractionRing.injective W.CoordinateRing W.FunctionField
      (h.trans (map_zero _).symm)
    have hu : IsUnit (algebraMap W.CoordinateRing (pdAffineIntersection W) (traceFrobY W)) :=
      IsLocalization.Away.algebraMap_isUnit (traceFrobY W)
    have u := hu.map f
    rw [hz,map_zero,map_zero] at u
    exact not_isUnit_zero u
  obtain ⟨g,_,eg⟩ := transport_overlap_embedding W hy
  constructor
  · intro x y eq
    exact IsFractionRing.injective W.CoordinateRing W.FunctionField
      ((eg x).symm.trans ((congrArg g (hf eq)).trans (eg y)))
  · exact hf.comp ((pdOverlapIso W).symm.injective.comp (transport_infinity_injective W (pdInfinityIntersection W)))
#print axioms transport_vertical_both
#print axioms transport_vertical_faithful
end Q484.Crystal
