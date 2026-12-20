import Q484.CrystalFull.TransportPowerKillPure
namespace Q484.Crystal
universe u
set_option maxHeartbeats 7000000
variable {R : Type u} [CommRing R] {I : Ideal R} {g : DividedPowers I}
    {W A : WeierstrassCurve.Affine R} [W.IsElliptic] [A.IsElliptic] {q : ℕ}
theorem TransportLiftDiagram.ofPureCharts {p n : ℕ}
    (m' : R) (hm : I = Ideal.span {m'}) (hp : p.Prime) (hn : (p : R)^n = 0)
    (P : TraceFrobAction g (p^n) A W q) (D₁ D₂ : Matrix (Fin 2) (Fin 2) R)
    {X Y Z : Type u} [CommRing X] [CommRing Y] [CommRing Z]
  [Algebra R X] [Algebra R Y] [Algebra R Z]
  [Algebra X Z] [Algebra Y Z] [IsScalarTower R X Z] [IsScalarTower R Y Z]

    {U V S : Type u} [CommRing U] [CommRing V] [CommRing S]
    [Algebra R U] [Algebra R V] [Algebra R S] [Algebra U S] [Algebra V S]
    [IsScalarTower R U S] [IsScalarTower R V S]
    (al : A.CoordinateRing →ₐ[R] X) (ar : pdInfinityRing A →ₐ[R] Y)
    (ah : pdAffineIntersection A →ₐ[R] Z)
    (au : ∀ x, ah (algebraMap A.CoordinateRing (pdAffineIntersection A) x) = algebraMap X Z (al x))
    (av : ∀ x, ah (algebraMap (pdInfinityRing A) (pdAffineIntersection A) x) = algebraMap Y Z (ar x))
    (wl : W.CoordinateRing →ₐ[R] U) (wr : pdInfinityRing W →ₐ[R] V)
    (wh : pdAffineIntersection W →ₐ[R] S)
    (wu : ∀ x, wh (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = algebraMap U S (wl x))
    (wv : ∀ x, wh (algebraMap (pdInfinityRing W) (pdAffineIntersection W) x) = algebraMap V S (wr x))
    (a₀l : A.CoordinateRing →ₐ[R] X) (a₀r : pdInfinityRing A →ₐ[R] Y)
    (a₀h : pdAffineIntersection A →ₐ[R] Z)
    (a₀u : ∀ x, a₀h (algebraMap A.CoordinateRing (pdAffineIntersection A) x) = algebraMap X Z (a₀l x))
    (a₀v : ∀ x, a₀h (algebraMap (pdInfinityRing A) (pdAffineIntersection A) x) = algebraMap Y Z (a₀r x))
    (w₀l : W.CoordinateRing →ₐ[R] U) (w₀r : pdInfinityRing W →ₐ[R] V)
    (w₀h : pdAffineIntersection W →ₐ[R] S)
    (w₀u : ∀ x, w₀h (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = algebraMap U S (w₀l x))
    (w₀v : ∀ x, w₀h (algebraMap (pdInfinityRing W) (pdAffineIntersection W) x) = algebraMap V S (w₀r x))
    {D E F : Type u} (b : PrimitiveCover R U V S X Y Z D E F)
    (v : D) (t : E) (hb : b.realized g (p^n))
    (mid : (R × R) ≃ₗ[R] (curveCech R U V S).homology)
    (last : (R × R) ≃ₗ[R] (curveCech R X Y Z).homology)
    (mata₀ : transportLiftMatrix (traceTransportBasis A).equiv last
      ((transportPureCover a₀l a₀r a₀h a₀u a₀v).homologyMap PUnit.unit PUnit.unit) = 1)
    (matw₀ : transportLiftMatrix (traceTransportBasis W).equiv mid
      ((transportPureCover w₀l w₀r w₀h w₀u w₀v).homologyMap PUnit.unit PUnit.unit) = 1)
    (mata : transportLiftMatrix (traceTransportBasis A).equiv last
      ((transportPureCover al ar ah au av).homologyMap PUnit.unit PUnit.unit) = D₁)
    (matw : transportLiftMatrix (traceTransportBasis W).equiv mid
      ((transportPureCover wl wr wh wu wv).homologyMap PUnit.unit PUnit.unit) = D₂)
    (hl : let π := Ideal.Quotient.mk (I.map (algebraMap R X))
      π (b.left.f v (wl (traceFrobX W))) = π ((al (traceFrobX A))^q) ∧
      π (b.left.f v (wl (traceFrobY W))) = π ((al (traceFrobY A))^q))
    (hr : let π := Ideal.Quotient.mk (I.map (algebraMap R Y))
      π (b.right.f t (wr (traceFrobT W))) = π ((ar (traceFrobT A))^q) ∧
      π (b.right.f t (wr (traceFrobZ W))) = π ((ar (traceFrobZ A))^q))
    (h₀l : let π := Ideal.Quotient.mk (I.map (algebraMap R X))
      π (b.left.f v (w₀l (traceFrobX W))) = π ((a₀l (traceFrobX A))^q) ∧
      π (b.left.f v (w₀l (traceFrobY W))) = π ((a₀l (traceFrobY A))^q))
    (h₀r : let π := Ideal.Quotient.mk (I.map (algebraMap R Y))
      π (b.right.f t (w₀r (traceFrobT W))) = π ((a₀r (traceFrobT A))^q) ∧
      π (b.right.f t (w₀r (traceFrobZ W))) = π ((a₀r (traceFrobZ A))^q))
    : TransportLiftDiagram P D₁ D₂ := by
  have hz : ((p^n : ℕ) : R) = 0 := by rw [Nat.cast_pow,hn]
  refine TransportLiftDiagram.ofCoordinates m' hm hp hn P D₁ D₂
    (transportPureCover al ar ah au av) (transportPureCover wl wr wh wu wv) b
    PUnit.unit PUnit.unit PUnit.unit PUnit.unit v t ?_ ?_ hb mid last
    (transportPureCover a₀l a₀r a₀h a₀u a₀v) (transportPureCover w₀l w₀r w₀h w₀u w₀v)
    PUnit.unit PUnit.unit PUnit.unit PUnit.unit ?_ ?_ mata₀ matw₀ mata matw ?_ ?_
  · exact transport_pure_realized_principal al ar ah au av g m' hm (pow_pos hp.pos n) hz
  · exact transport_pure_realized_principal wl wr wh wu wv g m' hm (pow_pos hp.pos n) hz
  · exact transport_pure_realized_principal a₀l a₀r a₀h a₀u a₀v g m' hm (pow_pos hp.pos n) hz
  · exact transport_pure_realized_principal w₀l w₀r w₀h w₀u w₀v g m' hm (pow_pos hp.pos n) hz
  · exact TransportPowerCoordinates.ofOverlap (transportPureCover al ar ah au av)
      PUnit.unit PUnit.unit PUnit.unit rfl rfl _ _ hl hr
  · exact TransportPowerCoordinates.ofOverlap (transportPureCover a₀l a₀r a₀h a₀u a₀v)
      PUnit.unit PUnit.unit PUnit.unit rfl rfl _ _ h₀l h₀r
#print axioms TransportLiftDiagram.ofPureCharts
end Q484.Crystal
