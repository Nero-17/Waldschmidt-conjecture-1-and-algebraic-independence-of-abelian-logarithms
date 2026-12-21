import Q484.CrystalFull.TransportTorsorCommonMap22

namespace Q484.CrystalFull
open Q484.Crystal
universe u
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1800000
attribute [local instance] traceTransportOverlapAlgebra

theorem torsorResidue23 {R U V S k T : Type u}
    [CommRing R] [CommRing U] [CommRing V] [CommRing S] [Field k] [CommRing T]
    [Algebra R U] [Algebra R V] [Algebra R S] [Algebra U S] [Algebra V S]
    [IsScalarTower R U S] [IsScalarTower R V S] [Algebra k T]
    (I : Ideal R) (W : WeierstrassCurve.Affine R) (E : WeierstrassCurve.Affine k)
    (L : W.CoordinateRing →ₐ[R] U ⧸ I.map (algebraMap R U))
    (H : pdInfinityRing W →ₐ[R] V ⧸ I.map (algebraMap R V))
    (w : pdAffineIntersection E →ₐ[k] T)
    (base : T →+* S ⧸ I.map (algebraMap R S))
    (hx : torsorResidue22 R I U S (L (traceFrobX W)) = base (w (pdLocX E (pdAffineIntersection E))))
    (hy : torsorResidue22 R I U S (L (traceFrobY W)) = base (w (pdLocY E (pdAffineIntersection E))))
    (ht : torsorResidue22 R I V S (H (traceFrobT W)) = base (w (pdInfX E (pdAffineIntersection E))))
    (hz : torsorResidue22 R I V S (H (traceFrobZ W)) = base (w (pdInfZ E (pdAffineIntersection E)))) :
    let x := fun v => torsorResidue22 R I U S (L v)
    let t := fun v => torsorResidue22 R I V S (H v)
    t (traceFrobT W) = x (traceFrobX W) * t (traceFrobZ W) ∧
    x (traceFrobY W) * t (traceFrobZ W) = 1 := by
  intro x t
  unfold x t
  rw [hx,hy,ht,hz]
  constructor
  · exact (congrArg (fun z => base (w z)) (trace_transport_overlap_coordinates E).1).trans
      (by rw [map_mul,map_mul])
  · rw [← map_mul,← map_mul,(trace_transport_overlap_coordinates E).2,map_one,map_one]

#print axioms torsorResidue23
end Q484.CrystalFull
