import Q484.CrystalFull.TransportAvoidKernelMaps
import Q484.CrystalFull.TransportAvoidKernelPair
import Q484.CrystalFull.TransportAvoidKernelCoordinates
import Q484.CrystalFull.TransportLiftSquareOpens
namespace Q484.Crystal
open Q484.CrystalFull
universe u
variable {k : Type u} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
set_option maxHeartbeats 6500000
theorem transport_vertical_special_maps {ι : Type*} [Finite ι] (E : WeierstrassCurve k) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (β : ι → AddMonoid.End E.toAffine.Point) (T : ι → Bool × Bool → MvPolynomial Bool k)
    (g : ∀ i, represents E (T i) (β i)) :
    ∃ c : k, let W := (transportVertical c • E).toAffine
      ∀ i, (∀ P, P ≠ 0 → β i P = 0 →
        affineCoords E.toAffine P true - c ≠ 0 ∧ affineCoords E.toAffine (-P) true - c ≠ 0) ∧
      ∃ (B : pdInfinityRing W) (e d : W.CoordinateRing) (n : ℕ),
        IsCoprime (traceFrobZ W) B ∧ IsCoprime (traceFrobY W * e) d ∧
        traceTransportOverlapMap W B =
          (algebraMap W.CoordinateRing (pdAffineIntersection W) e)^3 * traceTransportOverlapMap W (traceFrobZ W)^n ∧
        ∃ (pull : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField)
          (f : pdAffineIntersection W →ₐ[k] E.toAffine.FunctionField),
          tracePullEval A (β i) pull ∧ Function.Injective f ∧
          f (algebraMap W.CoordinateRing (pdAffineIntersection W) (traceFrobX W)) = traceGenericX E.toAffine ∧
          f (algebraMap W.CoordinateRing (pdAffineIntersection W) (traceFrobY W)) =
            traceGenericY E.toAffine - algebraMap k E.toAffine.FunctionField c ∧
        ∀ {V JW U S : Type u} [CommRing V] [CommRing JW] [CommRing U] [CommRing S]
   [Algebra k V] [Algebra k JW] [Algebra k U] [Algebra k S]
   [Algebra W.CoordinateRing JW] [Algebra (pdInfinityRing W) JW] [Algebra V JW]
   [Algebra (pdAffineIntersection W) JW] [Algebra (pdInfinityRing W) V]
   [IsScalarTower k (pdAffineIntersection W) JW] [IsScalarTower k (pdInfinityRing W) V]
   [IsScalarTower W.CoordinateRing (pdAffineIntersection W) JW]
   [IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) JW] [IsScalarTower (pdInfinityRing W) V JW]
   [Algebra V S] [Algebra W.CoordinateRing S] [Algebra U S] [Algebra JW S] [Algebra W.CoordinateRing U]
   [IsScalarTower k V S] [IsScalarTower k W.CoordinateRing S] [IsScalarTower k U S]
   [IsScalarTower k JW S] [IsScalarTower k W.CoordinateRing U]
   [IsScalarTower V JW S] [IsScalarTower W.CoordinateRing JW S] [IsScalarTower W.CoordinateRing U S]
   [IsLocalization.Away B V] [IsLocalization.Away d U] [IsLocalization.Away ((traceFrobY W * e)*d) S],
    ∃ (wl : W.CoordinateRing →ₐ[k] U) (wr : pdInfinityRing W →ₐ[k] V)
      (wh : pdAffineIntersection W →ₐ[k] S),
      (∀ x, wh (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = algebraMap U S (wl x)) ∧
      (∀ x, wh (algebraMap (pdInfinityRing W) (pdAffineIntersection W) x) = algebraMap V S (wr x)) ∧
      ∃ G : S →ₐ[k] E.toAffine.FunctionField, Function.Injective G ∧
        (∀ x, G (algebraMap W.CoordinateRing S x) = f (algebraMap W.CoordinateRing (pdAffineIntersection W) x)) ∧ ∀ x, G (wh x) = pull (f x) := by
  obtain ⟨c,h⟩ := transport_lift_opens E A β T g
  obtain ⟨m,hx,hy⟩ := transport_vertical_coordinates E A c
  refine ⟨c,?_⟩
  intro W i
  obtain ⟨avoid,pull,d,e,t,n,hp,ht,nd,ne,cp,hb,hn,_,_,hr,hs,_,_,cop,_⟩ := h i
  have nt : t.val ≠ 0 := by
    have co := transport_graph_coprime E (A.F 0) (traceGenericX E.toAffine) (traceGenericY E.toAffine) A.ox A.oy
      ((WeierstrassCurve.Affine.equation_iff ..).mp (trace_generic_nonsingular E.toAffine).1) c _ hn
    exact fun hz => co.1 (ht.symm.trans hz)
  obtain ⟨i',j,f,hf,ix,iy,_,jz,af,bf⟩ := transport_vertical_rings W m _ _ t.val c hx (hy.trans ht.symm) ht nt
  let C := Algebra.adjoin k ({traceGenericX E.toAffine/t.val,t.val⁻¹} : Set E.toAffine.FunctionField)
  let b : C := ⟨_,hb⟩
  let z : C := ⟨t.val⁻¹,Algebra.subset_adjoin (by simp)⟩
  have ia : i'.symm t = traceFrobY W := i'.symm_apply_eq.mpr (Subtype.ext iy.symm)
  have iz : j.symm z = traceFrobZ W := j.symm_apply_eq.mpr (Subtype.ext jz.symm)
  refine ⟨avoid,j.symm b,i'.symm e,i'.symm d,n,?_,?_,?_,pull,f,hp,hf,?_,?_,?_⟩
  · rw [← iz]
    exact (cop hb).map j.symm.toAlgHom.toRingHom
  · rw [← ia,← map_mul]
    exact cp.symm.map i'.symm.toAlgHom.toRingHom
  · apply hf
    change f ((pdOverlapIso W).symm (algebraMap (pdInfinityRing W) (pdInfinityIntersection W) (j.symm b))) =
      f (_ * ((pdOverlapIso W).symm (algebraMap (pdInfinityRing W) (pdInfinityIntersection W) (traceFrobZ W)))^n)
    rw [map_mul,bf,map_pow,af,map_pow,bf,i'.apply_symm_apply,j.apply_symm_apply,jz]
    change e.val^3 / t.val^n = _
    rw [div_eq_mul_inv,inv_pow]
  · exact (af _).trans ix
  · exact (af _).trans (iy.trans ht)
  · intro V JW U S
    intros
    have ne' : e.val ≠ 0 := fun h => ne (Subtype.ext h)
    obtain ⟨l,r,w,hl,hz,G,hG,eg,gw⟩ := transport_vertical_maps (V:=V) (JW:=JW) (U:=U) (S:=S)
      W _ C i' j f af bf pull (j.symm b) (traceFrobY W * i'.symm e) (i'.symm d)
      (by rw [j.apply_symm_apply]; exact div_ne_zero (pow_ne_zero _ ne') (pow_ne_zero _ nt))
      (by rw [map_mul,Subalgebra.coe_mul,iy,i'.apply_symm_apply]; exact mul_ne_zero nt ne')
      (by rw [i'.apply_symm_apply]; exact fun h => nd (Subtype.ext h))
      (by rw [i'.apply_symm_apply]; exact hr) (by rw [j.apply_symm_apply]; exact hs)
    exact ⟨l,r,w,hl,hz,G,hG,fun x => (eg x).trans (af x).symm,gw⟩
#print axioms transport_vertical_special_maps
end Q484.Crystal
