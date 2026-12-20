import Q484.CrystalFull.TransportPowerKillPolynomials
namespace Q484.Crystal
open MvPolynomial
set_option backward.isDefEq.respectTransparency true
universe u
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000

inductive TransportDoubleOpenData {R : Type u} [CommRing R] (I : Ideal R)
    (A W : WeierstrassCurve.Affine R) [A.IsElliptic] [W.IsElliptic] (p r : ℕ) :
    Matrix (Fin 2) (Fin 2) R → Matrix (Fin 2) (Fin 2) R → Prop where
  | mk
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
    (wl : W.CoordinateRing →ₐ[R] U) (wr : pdInfinityRing W →ₐ[R] V)
    (wh : pdAffineIntersection W →ₐ[R] S)
    (wu : ∀ x, wh (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = algebraMap U S (wl x))
    (wv : ∀ x, wh (algebraMap (pdInfinityRing W) (pdAffineIntersection W) x) = algebraMap V S (wr x))
    (aP aQ : MvPolynomial (Fin 2) R)
    (ha : ∀ j, aQ.coeff j - (aP.coeff j)^(p^r) ∈ I)
    (haA : eval₂ (algebraMap R (pdInfinityRing A)) ![traceFrobT A,traceFrobZ A] aP = aA)
    (haW : eval₂ (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] aQ = aW)
    (bP bQ : MvPolynomial (Fin 2) R)
    (hb : ∀ j, bQ.coeff j - (bP.coeff j)^(p^r) ∈ I)
    (hbA : eval₂ (algebraMap R (pdInfinityRing A)) ![traceFrobT A,traceFrobZ A] bP = bA)
    (hbW : eval₂ (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] bQ = bW)
    (cP cQ : MvPolynomial (Fin 2) R)
    (hc : ∀ j, cQ.coeff j - (cP.coeff j)^(p^r) ∈ I)
    (hcA : eval₂ (algebraMap R A.CoordinateRing) ![traceFrobX A,traceFrobY A] cP = cA)
    (hcW : eval₂ (algebraMap R W.CoordinateRing) ![traceFrobX W,traceFrobY W] cQ = cW)
    (dP dQ : MvPolynomial (Fin 2) R)
    (hd : ∀ j, dQ.coeff j - (dP.coeff j)^(p^r) ∈ I)
    (hdA : eval₂ (algebraMap R A.CoordinateRing) ![traceFrobX A,traceFrobY A] dP = dA)
    (hdW : eval₂ (algebraMap R W.CoordinateRing) ![traceFrobX W,traceFrobY W] dQ = dW)
    (left : TransportChartFractions I (p^r)
      ![algebraMap A.CoordinateRing X (traceFrobX A),algebraMap A.CoordinateRing X (traceFrobY A)] ![al (traceFrobX A),al (traceFrobY A)]
      ![algebraMap W.CoordinateRing U (traceFrobX W),algebraMap W.CoordinateRing U (traceFrobY W)] ![wl (traceFrobX W),wl (traceFrobY W)])
    (right : TransportChartFractions I (p^r)
      ![algebraMap (pdInfinityRing A) Y (traceFrobT A),algebraMap (pdInfinityRing A) Y (traceFrobZ A)] ![ar (traceFrobT A),ar (traceFrobZ A)]
      ![algebraMap (pdInfinityRing W) V (traceFrobT W),algebraMap (pdInfinityRing W) V (traceFrobZ W)] ![wr (traceFrobT W),wr (traceFrobZ W)])
    : TransportDoubleOpenData I A W p r
      (transportLiftMatrix (traceTransportBasis A).equiv ((traceTransportBasis A).equiv.trans (transportDoubleRefine R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) Y JA X Z aA bA cA dA habA hcdA))
      ((transportPureCover al ar ah au av).homologyMap PUnit.unit PUnit.unit))
      (transportLiftMatrix (traceTransportBasis W).equiv ((traceTransportBasis W).equiv.trans (transportDoubleRefine R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) V JW U S aW bW cW dW habW hcdW))
      ((transportPureCover wl wr wh wu wv).homologyMap PUnit.unit PUnit.unit))

theorem TransportLiftDiagram.ofDoubleOpenData
    {R : Type u} [CommRing R] {I : Ideal R} {g : DividedPowers I}
    {W A : WeierstrassCurve.Affine R} [W.IsElliptic] [A.IsElliptic]
    {p n r : ℕ} [Fact p.Prime] (hpi : (p:R) ∈ I)
    (m' : R) (hm : I = Ideal.span {m'}) (hp : p.Prime) (hn : (p : R)^n = 0)
    (P : TraceFrobAction g (p^n) A W (p^r)) {D₁ D₂ : Matrix (Fin 2) (Fin 2) R}
    (data : TransportDoubleOpenData I A W p r D₁ D₂) : TransportLiftDiagram P D₁ D₂ := by
  cases data with
  | mk aA bA cA dA habA hcdA aW bW cW dW habW hcdW al ar ah au av wl wr wh wu wv
      aP aQ ha haA haW bP bQ hb hbA hbW cP cQ hc hcA hcW dP dQ hd hdA hdW left right =>
    exact TransportLiftDiagram.ofOpenPolynomials hpi m' hm hp hn P _ _
      aA bA cA dA habA hcdA aW bW cW dW habW hcdW al ar ah au av wl wr wh wu wv
      aP aQ ha haA haW bP bQ hb hbA hbW cP cQ hc hcA hcW dP dQ hd hdA hdW rfl rfl left right
#print axioms TransportLiftDiagram.ofDoubleOpenData
end Q484.Crystal
