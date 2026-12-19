import Q484.CrystalFull.TransportLiftSquare
import Q484.Crystal.TraceTransportMatrixAction
namespace Q484.Crystal
universe u
variable {R : Type u} [CommRing R] {I : Ideal R} {g : DividedPowers I} {N : ℕ}
variable {X Y Z : Type u} [CommRing X] [CommRing Y] [CommRing Z]
  [Algebra R X] [Algebra R Y] [Algebra R Z]
  [Algebra X Z] [Algebra Y Z] [IsScalarTower R X Z] [IsScalarTower R Y Z]
  {L M J : Type*}
variable {W : WeierstrassCurve.Affine R} [W.IsElliptic]


set_option maxHeartbeats 4500000 in
theorem transport_lift_square
    {A : WeierstrassCurve.Affine R} [A.IsElliptic] {q : ℕ}
    (P : TraceFrobAction g N A W q)
    {U V S : Type u} [CommRing U] [CommRing V] [CommRing S]
    [Algebra R U] [Algebra R V] [Algebra R S] [Algebra U S] [Algebra V S]
    [IsScalarTower R U S] [IsScalarTower R V S]
    {D E F D' E' F' D'' E'' F'' : Type*}
    (a : PrimitiveCover R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) X Y Z D E F)
    (w : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) U V S D' E' F')
    (b : PrimitiveCover R U V S X Y Z D'' E'' F'')
    (H : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) X Y Z L M J)
    (i : D) (j : E) (k : D') (m : E') (v : D'') (t : E'') (r : L) (s : M)
    (ha : a.realized g N) (hw : w.realized g N) (hb : b.realized g N) (hH : H.realized g N)
    (al : ∃ l, ∀ x, H.left.f l x = a.left.f i (P.cover.left.f P.start x))
    (ar : ∃ l, ∀ y, H.right.f l y = a.right.f j (P.cover.right.f P.stop y))
    (wl : ∃ l, ∀ x, H.left.f l x = b.left.f v (w.left.f k x))
    (wr : ∃ l, ∀ y, H.right.f l y = b.right.f t (w.right.f m y))
    (mid : (R × R) ≃ₗ[R] (curveCech R U V S).homology)
    (last : (R × R) ≃ₗ[R] (curveCech R X Y Z).homology)
    (refineP : transportLiftMatrix mid last (b.homologyMap v t) = P.matrix) :
    P.matrix * transportLiftMatrix (traceTransportBasis A).equiv last (a.homologyMap i j) =
      transportLiftMatrix (traceTransportBasis W).equiv mid (w.homologyMap k m) * P.matrix := by
  have lhs := transport_lift_composite P.cover a H P.start P.stop i j r s P.real ha hH al ar
    (traceTransportBasis A).equiv last
  have rhs := transport_lift_composite w b H k m v t r s hw hb hH wl wr mid last
  rw [refineP] at rhs
  exact lhs.trans rhs.symm

#print axioms transport_lift_square
end Q484.Crystal
