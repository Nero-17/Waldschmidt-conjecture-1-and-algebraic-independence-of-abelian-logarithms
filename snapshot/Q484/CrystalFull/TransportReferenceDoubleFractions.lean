import Q484.CrystalFull.TransportReferenceDouble
import Q484.CrystalFull.TransportPowerKillModPair
import Q484.CrystalFull.TransportChartFractions
import Q484.CrystalFull.TransportPowerKillDouble
namespace Q484.Crystal
set_option backward.isDefEq.respectTransparency true
universe u
set_option maxHeartbeats 7000000
variable {R : Type u} [CommRing R] {I : Ideal R} {g : DividedPowers I}
    {W A : WeierstrassCurve.Affine R} [W.IsElliptic] [A.IsElliptic] 
theorem TransportLiftDiagram.ofReferenceDoubleFractions {p n r : ℕ} [Fact p.Prime] (hpi : (p:R) ∈ I)
    (m' : R) (hm : I = Ideal.span {m'}) (hp : p.Prime) (hn : (p : R)^n = 0)
    (P : TraceFrobAction g (p^n) A W (p^r)) (D₁ D₂ : Matrix (Fin 2) (Fin 2) R)
   {Y JA X Z : Type u} [CommRing Y] [CommRing JA]
  [CommRing X] [CommRing Z]
  [Algebra R Y] [Algebra R JA]
  [Algebra R X] [Algebra R Z]
  [Algebra A.CoordinateRing JA] [Algebra (pdInfinityRing A) JA] [Algebra Y JA] [Algebra (pdAffineIntersection A) JA] [Algebra (pdInfinityRing A) Y]
  [IsScalarTower R A.CoordinateRing JA] [IsScalarTower R (pdInfinityRing A) JA] [IsScalarTower R Y JA]
  [IsScalarTower R (pdAffineIntersection A) JA] [IsScalarTower R (pdInfinityRing A) Y]
  [IsScalarTower A.CoordinateRing (pdAffineIntersection A) JA] [IsScalarTower (pdInfinityRing A) (pdAffineIntersection A) JA] [IsScalarTower (pdInfinityRing A) Y JA]
  [Algebra Y Z] [Algebra A.CoordinateRing Z] [Algebra X Z] [Algebra JA Z] [Algebra A.CoordinateRing X]
  [IsScalarTower R Y Z] [IsScalarTower R A.CoordinateRing Z] [IsScalarTower R X Z]
  [IsScalarTower R JA Z] [IsScalarTower R A.CoordinateRing X]
  [IsScalarTower Y JA Z] [IsScalarTower A.CoordinateRing JA Z] [IsScalarTower A.CoordinateRing X Z]
  (aA bA : (pdInfinityRing A)) (cA dA : A.CoordinateRing)
  [IsLocalization.Away aA (pdAffineIntersection A)] [IsLocalization.Away bA Y]
  [IsLocalization.Away (aA*bA) JA] [IsLocalization.Away (algebraMap (pdInfinityRing A) Y aA) JA]
  [IsLocalization.Away cA JA] [IsLocalization.Away dA X]
  [IsLocalization.Away (cA*dA) Z] [IsLocalization.Away (algebraMap A.CoordinateRing X cA) Z]
    (habA : IsCoprime aA bA) (hcdA : IsCoprime cA dA)
   {V JW U S : Type u} [CommRing V] [CommRing JW]
  [CommRing U] [CommRing S]
  [Algebra R V] [Algebra R JW]
  [Algebra R U] [Algebra R S]
  [Algebra W.CoordinateRing JW] [Algebra (pdInfinityRing W) JW] [Algebra V JW] [Algebra (pdAffineIntersection W) JW] [Algebra (pdInfinityRing W) V]
  [IsScalarTower R W.CoordinateRing JW] [IsScalarTower R (pdInfinityRing W) JW] [IsScalarTower R V JW]
  [IsScalarTower R (pdAffineIntersection W) JW] [IsScalarTower R (pdInfinityRing W) V]
  [IsScalarTower W.CoordinateRing (pdAffineIntersection W) JW] [IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) JW] [IsScalarTower (pdInfinityRing W) V JW]
  [Algebra V S] [Algebra W.CoordinateRing S] [Algebra U S] [Algebra JW S] [Algebra W.CoordinateRing U]
  [IsScalarTower R V S] [IsScalarTower R W.CoordinateRing S] [IsScalarTower R U S]
  [IsScalarTower R JW S] [IsScalarTower R W.CoordinateRing U]
  [IsScalarTower V JW S] [IsScalarTower W.CoordinateRing JW S] [IsScalarTower W.CoordinateRing U S]
  (aW bW : (pdInfinityRing W)) (cW dW : W.CoordinateRing)
  [IsLocalization.Away aW (pdAffineIntersection W)] [IsLocalization.Away bW V]
  [IsLocalization.Away (aW*bW) JW] [IsLocalization.Away (algebraMap (pdInfinityRing W) V aW) JW]
  [IsLocalization.Away cW JW] [IsLocalization.Away dW U]
  [IsLocalization.Away (cW*dW) S] [IsLocalization.Away (algebraMap W.CoordinateRing U cW) S]
    (habW : IsCoprime aW bW) (hcdW : IsCoprime cW dW)
    (al : A.CoordinateRing →ₐ[R] X) (ar : pdInfinityRing A →ₐ[R] Y)
    (ah : pdAffineIntersection A →ₐ[R] Z)
    (au : ∀ x, ah (algebraMap A.CoordinateRing (pdAffineIntersection A) x) = algebraMap X Z (al x))
    (av : ∀ x, ah (algebraMap (pdInfinityRing A) (pdAffineIntersection A) x) = algebraMap Y Z (ar x))
    {Lw Mw Jw : Type u}
    (w : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) U V S Lw Mw Jw)
    (iw : Lw) (jw : Mw) (realw : w.realized g (p^n))
    (f : U →ₐ[R] X) (k : V →ₐ[R] Y) (l l' : S →ₐ[R] Z)
    (hl : ∀ x, l (algebraMap U S x) = algebraMap X Z (f x))
    (hr : ∀ y, l' (algebraMap V S y) = algebraMap Y Z (k y))
    (hx : l (algebraMap W.CoordinateRing S (traceFrobX W)) -
      l' (algebraMap W.CoordinateRing S (traceFrobX W)) ∈ I.map (algebraMap R Z))
    (hy : l (algebraMap W.CoordinateRing S (traceFrobY W)) -
      l' (algebraMap W.CoordinateRing S (traceFrobY W)) ∈ I.map (algebraMap R Z))
    (mata : transportLiftMatrix (traceTransportBasis A).equiv ((traceTransportBasis A).equiv.trans (transportDoubleRefine R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) Y JA X Z aA bA cA dA habA hcdA))
      ((transportPureCover al ar ah au av).homologyMap PUnit.unit PUnit.unit) = D₁)
    (matw : transportLiftMatrix (traceTransportBasis W).equiv ((traceTransportBasis W).equiv.trans (transportDoubleRefine R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) V JW U S aW bW cW dW habW hcdW))
      (w.homologyMap iw jw) = D₂)
    (left : TransportChartFractions' I (p^r)
      ![algebraMap A.CoordinateRing X (traceFrobX A),algebraMap A.CoordinateRing X (traceFrobY A)] ![al (traceFrobX A),al (traceFrobY A)]
      ![algebraMap W.CoordinateRing U (traceFrobX W),algebraMap W.CoordinateRing U (traceFrobY W)] ![w.left.f iw (traceFrobX W),w.left.f iw (traceFrobY W)])
    (right : TransportChartFractions' I (p^r)
      ![algebraMap (pdInfinityRing A) Y (traceFrobT A),algebraMap (pdInfinityRing A) Y (traceFrobZ A)] ![ar (traceFrobT A),ar (traceFrobZ A)]
      ![algebraMap (pdInfinityRing W) V (traceFrobT W),algebraMap (pdInfinityRing W) V (traceFrobZ W)] ![w.right.f jw (traceFrobT W),w.right.f jw (traceFrobZ W)])
    (h₀l : let π := Ideal.Quotient.mk (I.map (algebraMap R X))
      π (f (algebraMap W.CoordinateRing U (traceFrobX W))) = π ((algebraMap A.CoordinateRing X (traceFrobX A))^(p^r)) ∧
      π (f (algebraMap W.CoordinateRing U (traceFrobY W))) = π ((algebraMap A.CoordinateRing X (traceFrobY A))^(p^r)))
    (h₀r : let π := Ideal.Quotient.mk (I.map (algebraMap R Y))
      π (k (algebraMap (pdInfinityRing W) V (traceFrobT W))) = π ((algebraMap (pdInfinityRing A) Y (traceFrobT A))^(p^r)) ∧
      π (k (algebraMap (pdInfinityRing W) V (traceFrobZ W))) = π ((algebraMap (pdInfinityRing A) Y (traceFrobZ A))^(p^r)))
    : TransportLiftDiagram P D₁ D₂ := by
  obtain ⟨b,hb,bf,bk⟩ := transport_power_common g m' hm hp hn W (cW*dW) f k l l' hl hr hx hy
  refine TransportLiftDiagram.ofReferenceDoubleCharts (JA:=JA) (JW:=JW) m' hm hp hn P D₁ D₂
    aA bA cA dA habA hcdA aW bW cW dW habW hcdW al ar ah au av w iw jw realw
    b PUnit.unit PUnit.unit hb mata matw ?_ ?_ ?_ ?_
  · rw [bf]
    obtain ⟨J,D,J',D',hJ,hD,h1,h2,h3⟩ := left
    exact transport_fraction_pair' (r := r) I hpi f
      ![algebraMap A.CoordinateRing X (traceFrobX A),algebraMap A.CoordinateRing X (traceFrobY A)] ![al (traceFrobX A),al (traceFrobY A)]
      ![algebraMap W.CoordinateRing U (traceFrobX W),algebraMap W.CoordinateRing U (traceFrobY W)] ![w.left.f iw (traceFrobX W),w.left.f iw (traceFrobY W)]
      J D J' D' hJ hD h1 h2 h3 h₀l
  · rw [bk]
    obtain ⟨J,D,J',D',hJ,hD,h1,h2,h3⟩ := right
    exact transport_fraction_pair' (r := r) I hpi k
      ![algebraMap (pdInfinityRing A) Y (traceFrobT A),algebraMap (pdInfinityRing A) Y (traceFrobZ A)] ![ar (traceFrobT A),ar (traceFrobZ A)]
      ![algebraMap (pdInfinityRing W) V (traceFrobT W),algebraMap (pdInfinityRing W) V (traceFrobZ W)] ![w.right.f jw (traceFrobT W),w.right.f jw (traceFrobZ W)]
      J D J' D' hJ hD h1 h2 h3 h₀r
  · rw [bf]; exact h₀l
  · rw [bk]; exact h₀r
#print axioms TransportLiftDiagram.ofReferenceDoubleFractions
end Q484.Crystal
