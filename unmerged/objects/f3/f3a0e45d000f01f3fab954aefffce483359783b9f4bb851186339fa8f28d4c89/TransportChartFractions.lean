import Q484.CrystalFull.TransportPowerKillCharts
import Q484.CrystalFull.TransportFractionPair
import Q484.CrystalFull.TransportPowerKillCommon
namespace Q484.Crystal
open MvPolynomial
universe u
set_option maxHeartbeats 7000000
def TransportChartFractions {R U V : Type u} [CommRing R] [CommRing U] [CommRing V] [Algebra R U] [Algebra R V]
    (I : Ideal R) (q : ℕ) (s t : Fin 2 → U) (s' t' : Fin 2 → V) : Prop :=
    ∃ P D P' D' : Fin 2 → MvPolynomial (Fin 2) R,
    (∀ i j, (P' i).coeff j - ((P i).coeff j)^q ∈ I) ∧
    (∀ i j, (D' i).coeff j - ((D i).coeff j)^q ∈ I) ∧
    (∀ i, t i * eval₂ (algebraMap R U) s (D i) = eval₂ (algebraMap R U) s (P i)) ∧
    (∀ i, t' i * eval₂ (algebraMap R V) s' (D' i) = eval₂ (algebraMap R V) s' (P' i)) ∧
    (∀ i, IsUnit (eval₂ (algebraMap R U) s (D i)))
variable {R : Type u} [CommRing R] {I : Ideal R} {g : DividedPowers I}
    {W A : WeierstrassCurve.Affine R} [W.IsElliptic] [A.IsElliptic] 
theorem TransportLiftDiagram.ofFractions {p n r : ℕ} [Fact p.Prime] (hpi : (p:R) ∈ I)
    (m' : R) (hm : I = Ideal.span {m'}) (hp : p.Prime) (hn : (p : R)^n = 0)
    (P : TraceFrobAction g (p^n) A W (p^r)) (D₁ D₂ : Matrix (Fin 2) (Fin 2) R)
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
    [Algebra W.CoordinateRing S] [IsScalarTower R W.CoordinateRing S]
    (den : W.CoordinateRing) [IsLocalization.Away den S]
    (f : U →ₐ[R] X) (k : V →ₐ[R] Y) (l l' : S →ₐ[R] Z)
    (hl : ∀ x, l (algebraMap U S x) = algebraMap X Z (f x))
    (hr : ∀ y, l' (algebraMap V S y) = algebraMap Y Z (k y))
    (hx : l (algebraMap W.CoordinateRing S (traceFrobX W)) -
      l' (algebraMap W.CoordinateRing S (traceFrobX W)) ∈ I.map (algebraMap R Z))
    (hy : l (algebraMap W.CoordinateRing S (traceFrobY W)) -
      l' (algebraMap W.CoordinateRing S (traceFrobY W)) ∈ I.map (algebraMap R Z))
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
    (left : TransportChartFractions I (p^r)
      ![a₀l (traceFrobX A),a₀l (traceFrobY A)] ![al (traceFrobX A),al (traceFrobY A)]
      ![w₀l (traceFrobX W),w₀l (traceFrobY W)] ![wl (traceFrobX W),wl (traceFrobY W)])
    (right : TransportChartFractions I (p^r)
      ![a₀r (traceFrobT A),a₀r (traceFrobZ A)] ![ar (traceFrobT A),ar (traceFrobZ A)]
      ![w₀r (traceFrobT W),w₀r (traceFrobZ W)] ![wr (traceFrobT W),wr (traceFrobZ W)])
    (h₀l : let π := Ideal.Quotient.mk (I.map (algebraMap R X))
      π (f (w₀l (traceFrobX W))) = π ((a₀l (traceFrobX A))^(p^r)) ∧
      π (f (w₀l (traceFrobY W))) = π ((a₀l (traceFrobY A))^(p^r)))
    (h₀r : let π := Ideal.Quotient.mk (I.map (algebraMap R Y))
      π (k (w₀r (traceFrobT W))) = π ((a₀r (traceFrobT A))^(p^r)) ∧
      π (k (w₀r (traceFrobZ W))) = π ((a₀r (traceFrobZ A))^(p^r)))
    : TransportLiftDiagram P D₁ D₂ := by
  obtain ⟨b,hb,bf,bk⟩ := transport_power_common g m' hm hp hn W den f k l l' hl hr hx hy
  refine TransportLiftDiagram.ofPureCharts m' hm hp hn P D₁ D₂ al ar ah au av wl wr wh wu wv
    a₀l a₀r a₀h a₀u a₀v w₀l w₀r w₀h w₀u w₀v b PUnit.unit PUnit.unit hb mid last
    mata₀ matw₀ mata matw ?_ ?_ ?_ ?_
  · rw [bf]
    obtain ⟨J,D,J',D',hJ,hD,h1,h2,h3⟩ := left
    exact transport_fraction_pair (r := r) I hpi f
      ![a₀l (traceFrobX A),a₀l (traceFrobY A)] ![al (traceFrobX A),al (traceFrobY A)]
      ![w₀l (traceFrobX W),w₀l (traceFrobY W)] ![wl (traceFrobX W),wl (traceFrobY W)]
      J D J' D' hJ hD h1 h2 h3 h₀l
  · rw [bk]
    obtain ⟨J,D,J',D',hJ,hD,h1,h2,h3⟩ := right
    exact transport_fraction_pair (r := r) I hpi k
      ![a₀r (traceFrobT A),a₀r (traceFrobZ A)] ![ar (traceFrobT A),ar (traceFrobZ A)]
      ![w₀r (traceFrobT W),w₀r (traceFrobZ W)] ![wr (traceFrobT W),wr (traceFrobZ W)]
      J D J' D' hJ hD h1 h2 h3 h₀r
  · rw [bf]; exact h₀l
  · rw [bk]; exact h₀r
#print axioms TransportLiftDiagram.ofFractions
end Q484.Crystal
