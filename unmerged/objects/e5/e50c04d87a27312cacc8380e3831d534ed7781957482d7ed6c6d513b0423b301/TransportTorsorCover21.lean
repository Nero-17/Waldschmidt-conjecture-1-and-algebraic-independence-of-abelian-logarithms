import Q484.CrystalFull.TransportTorsorMixedCell21
namespace Q484.Crystal
universe u
set_option maxHeartbeats 2500000

theorem torsorCoverCell21 {R U V S A : Type u}
    [CommRing R] [CommRing U] [CommRing V] [CommRing S] [CommRing A]
    [Algebra R U] [Algebra R V] [Algebra R S] [Algebra U S] [Algebra V S]
    [IsScalarTower R U S] [IsScalarTower R V S]
    (W : WeierstrassCurve.Affine R) [W.IsElliptic] {L M J : Type u}
    (P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) U V S L M J)
    (v : R × R) (ρ : A →+* S) (old new h k : A)
    (i i' : L) (j j' : M) (s s' : U) (t t' : V) :
    let z := ((traceTransportBasis W).vector v).val
    ρ old = (P.oneMap i j z).2 - algebraMap U S s + algebraMap V S t →
    ρ new = (P.oneMap i' j' z).2 - algebraMap U S s' + algebraMap V S t' →
    ρ h = algebraMap U S (P.left.integral i i' z.1.1 + s - s') →
    ρ k = algebraMap V S (P.right.integral j j' z.1.2 + t - t') →
    ρ (new - old - (h - k)) = 0 := by
  intro z ho hn hh hk
  apply torsorCell21.zero
  refine torsorMixedCell21 W P.both v ρ old new h k (P.l i) (P.r j) (P.l i') (P.r j')
    (algebraMap U S s) (algebraMap V S t) (algebraMap U S s') (algebraMap V S t') ho hn ?_ ?_
  · rw [P.li,hh,map_sub,map_add]
  · rw [P.ri,hk,map_sub,map_add]

#print axioms torsorCoverCell21
end Q484.Crystal
