import Q484.CrystalFull.TransportPowerKillReference
namespace Q484.Crystal
universe u
variable {R U V S : Type u} [CommRing R] [CommRing U] [CommRing V] [CommRing S]
  [Algebra R U] [Algebra R V] [Algebra R S]
  [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]
set_option maxHeartbeats 3000000
theorem transport_reference_overlap
    {K U₀ V₀ S₀ : Type u} [CommRing K] [CommRing U₀] [CommRing V₀] [CommRing S₀]
    [Algebra K U₀] [Algebra K V₀] [Algebra K S₀] [Algebra U₀ S₀] [Algebra V₀ S₀]
    (I : Ideal R) (W : WeierstrassCurve.Affine R) (E : WeierstrassCurve.Affine K)
    (f : W.CoordinateRing →ₐ[R] U) (k : pdInfinityRing W →ₐ[R] V)
    (wl : E.CoordinateRing →ₐ[K] U₀) (wr : pdInfinityRing E →ₐ[K] V₀)
    (wh : pdAffineIntersection E →ₐ[K] S₀)
    (wu : ∀ x, wh (algebraMap E.CoordinateRing (pdAffineIntersection E) x) = algebraMap U₀ S₀ (wl x))
    (wv : ∀ x, wh (traceTransportOverlapMap E x) = algebraMap V₀ S₀ (wr x))
    (a : U →+* U₀) (b : V →+* V₀) (c : S →+* S₀)
    (ker : RingHom.ker c ≤ I.map (algebraMap R S))
    (au : ∀ x, c (algebraMap U S x) = algebraMap U₀ S₀ (a x))
    (bv : ∀ x, c (algebraMap V S x) = algebraMap V₀ S₀ (b x))
    (hx : a (f (traceFrobX W)) = wl (traceFrobX E))
    (hy : a (f (traceFrobY W)) = wl (traceFrobY E))
    (ht : b (k (traceFrobT W)) = wr (traceFrobT E))
    (hz : b (k (traceFrobZ W)) = wr (traceFrobZ E)) :
    let π := Ideal.Quotient.mk (I.map (algebraMap R S))
    let x := fun v => π (algebraMap U S (f v))
    let t := fun v => π (algebraMap V S (k v))
    t (traceFrobT W) = x (traceFrobX W) * t (traceFrobZ W) ∧
    x (traceFrobY W) * t (traceFrobZ W) = 1 := by
  have descend {x y : S} (h : c x = c y) :
      Ideal.Quotient.mk (I.map (algebraMap R S)) x =
      Ideal.Quotient.mk (I.map (algebraMap R S)) y := by
    apply Ideal.Quotient.eq.mpr
    apply ker
    rw [RingHom.mem_ker,map_sub,h,sub_self]
  dsimp only
  constructor
  · rw [← map_mul]
    apply descend
    rw [map_mul,au,bv,bv,hx,ht,hz,← wu,← wv,← wv,← map_mul]
    exact congrArg wh (trace_transport_overlap_coordinates E).1
  · rw [← map_mul,← map_one (Ideal.Quotient.mk (I.map (algebraMap R S)))]
    apply descend
    rw [map_mul,au,bv,hy,hz,← wu,← wv,← map_mul,map_one,← map_one wh]
    exact congrArg wh (trace_transport_overlap_coordinates E).2
#print axioms transport_reference_overlap
end Q484.Crystal
