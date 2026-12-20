import Q484.CrystalFull.TransportAvoidKernelRings
namespace Q484.Crystal
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 2500000
theorem transport_vertical_pair (W : WeierstrassCurve.Affine k)
    (m : W.FunctionField ≃ₐ[k] K) (x y t : K) (c : k)
    (hx : m (traceGenericX W) = x) (hy : m (traceGenericY W) = t)
    (ht : t = y - algebraMap k K c) (nt : t ≠ 0) :
    let R := Algebra.adjoin k ({x,y} : Set K)
    let S := Algebra.adjoin k ({x/t,t⁻¹} : Set K)
    ∀ (d e a : R) (b z : S) (n : ℕ), a.val = t → z.val = t⁻¹ →
    IsCoprime d (a*e) → IsCoprime z b → b.val = e.val^3/t^n →
    ∃ (B : pdInfinityRing W) (E D : W.CoordinateRing),
      IsCoprime (traceFrobZ W) B ∧ IsCoprime (traceFrobY W * E) D ∧
      traceTransportOverlapMap W B =
        (algebraMap W.CoordinateRing (pdAffineIntersection W) E)^3 * traceTransportOverlapMap W (traceFrobZ W)^n := by
  intro R S d e a b z n ha hz h cp he
  obtain ⟨i,j,f,hf,_,iy,_,jz,af,bf⟩ := transport_vertical_rings W m x y t c hx hy ht nt
  have ia : i.symm a = traceFrobY W := i.symm_apply_eq.mpr (Subtype.ext (ha.trans iy.symm))
  have iz : j.symm z = traceFrobZ W := j.symm_apply_eq.mpr (Subtype.ext (hz.trans jz.symm))
  refine ⟨j.symm b,i.symm e,i.symm d,?_,?_,?_⟩
  · rw [← iz]
    exact cp.map j.symm.toAlgHom.toRingHom
  · rw [← ia,← map_mul]
    exact h.symm.map i.symm.toAlgHom.toRingHom
  apply hf
  change f ((pdOverlapIso W).symm (algebraMap (pdInfinityRing W) (pdInfinityIntersection W) (j.symm b))) =
    f (_ * ((pdOverlapIso W).symm (algebraMap (pdInfinityRing W) (pdInfinityIntersection W) (traceFrobZ W)))^n)
  rw [map_mul,bf,map_pow,af,map_pow,bf,i.apply_symm_apply,j.apply_symm_apply,jz,he,div_eq_mul_inv,inv_pow]
#print axioms transport_vertical_pair
end Q484.Crystal
