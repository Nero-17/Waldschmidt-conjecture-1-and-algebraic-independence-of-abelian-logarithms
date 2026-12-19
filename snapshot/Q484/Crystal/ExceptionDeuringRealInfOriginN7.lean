import Q484.Crystal.ExceptionDeuringRealInfExistsN7

namespace Q484.Crystal.NeroFirstCopy

theorem firstDeuringRealInfOriginN7 {R L : Type*} [CommRing R] [Field L] [Algebra R L]
    (W : WeierstrassCurve.Affine R) (B : pdInfinityRing W)
    (cp : IsCoprime (traceFrobZ W) B)
    (V : Type*) [CommRing V] [Algebra (pdInfinityRing W) V] [IsLocalization.Away B V] :
    ∃ (r : pdInfinityRing W →ₐ[R] L) (s : V →+* L),
      r (traceFrobT W) = 0 ∧ r (traceFrobZ W) = 0 ∧ r B ≠ 0 ∧
      (∀ a, s (algebraMap (pdInfinityRing W) V a) = r a) ∧
      s (algebraMap (pdInfinityRing W) V (traceFrobT W)) = 0 ∧
      s (algebraMap (pdInfinityRing W) V (traceFrobZ W)) = 0 ∧
      s (algebraMap (pdInfinityRing W) V B) ≠ 0 := by
  obtain ⟨r,ht,hz⟩ := trace_infinity_point W (0 : L) 0 (pdInfinity_origin W).1
  have rz : r (traceFrobZ W) = 0 := hz
  have nz : r B ≠ 0 := by
    intro h
    obtain ⟨a,b,e⟩ := cp
    have bad := congrArg r e
    rw [map_add,map_mul,map_mul,rz,h,mul_zero,mul_zero,zero_add,map_one] at bad
    exact zero_ne_one bad
  have unit : IsUnit (r.toRingHom B) := isUnit_iff_ne_zero.mpr nz
  let s : V →+* L := IsLocalization.Away.lift B unit
  have sr (a : pdInfinityRing W) : s (algebraMap (pdInfinityRing W) V a) = r a :=
    IsLocalization.Away.lift_eq B (S:=V) (g:=r.toRingHom) unit a
  exact ⟨r,s,ht,rz,nz,sr,(sr _).trans ht,(sr _).trans rz,fun h => nz ((sr B).symm.trans h)⟩

#print axioms firstDeuringRealInfOriginN7
end Q484.Crystal.NeroFirstCopy
