import Q484.CrystalFull.TransportPowerKillOpenPair
import Q484.CrystalFull.TransportLiftSquareFrobPair
import Q484.CrystalFull.TransportPowerKillUnit
import Q484.CrystalFull.TransportPowerKillDoubleOpen
import Q484.CrystalFull.TransportPowerKillResidue
import Q484.CrystalFull.TransportDoubleFractions
import Q484.CrystalFull.TransportChartFractions
import Q484.CrystalFull.TransportPowerKillDouble
namespace Q484.Crystal
open MvPolynomial
set_option backward.isDefEq.respectTransparency true
universe u
set_option maxHeartbeats 7000000
variable {R : Type u} [CommRing R] {I : Ideal R} {g : DividedPowers I}
    {W A : WeierstrassCurve.Affine R} [W.IsElliptic] [A.IsElliptic] 
theorem TransportLiftDiagram.ofOpenPolynomials {p n r : ℕ} [Fact p.Prime] (hpi : (p:R) ∈ I)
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
    (mata : transportLiftMatrix (traceTransportBasis A).equiv ((traceTransportBasis A).equiv.trans (transportDoubleRefine R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) Y JA X Z aA bA cA dA habA hcdA))
      ((transportPureCover al ar ah au av).homologyMap PUnit.unit PUnit.unit) = D₁)
    (matw : transportLiftMatrix (traceTransportBasis W).equiv ((traceTransportBasis W).equiv.trans (transportDoubleRefine R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) V JW U S aW bW cW dW habW hcdW))
      ((transportPureCover wl wr wh wu wv).homologyMap PUnit.unit PUnit.unit) = D₂)
    (left : TransportChartFractions I (p^r)
      ![algebraMap A.CoordinateRing X (traceFrobX A),algebraMap A.CoordinateRing X (traceFrobY A)] ![al (traceFrobX A),al (traceFrobY A)]
      ![algebraMap W.CoordinateRing U (traceFrobX W),algebraMap W.CoordinateRing U (traceFrobY W)] ![wl (traceFrobX W),wl (traceFrobY W)])
    (right : TransportChartFractions I (p^r)
      ![algebraMap (pdInfinityRing A) Y (traceFrobT A),algebraMap (pdInfinityRing A) Y (traceFrobZ A)] ![ar (traceFrobT A),ar (traceFrobZ A)]
      ![algebraMap (pdInfinityRing W) V (traceFrobT W),algebraMap (pdInfinityRing W) V (traceFrobZ W)] ![wr (traceFrobT W),wr (traceFrobZ W)])
    : TransportLiftDiagram P D₁ D₂ := by
  obtain ⟨f,hf,hl⟩ := transport_frob_left (U:=U) (X:=X) hpi m' hm hn P dA dW dP dQ hd hdA hdW
  obtain ⟨k,hk,hr⟩ := transport_frob_right (U:=V) (X:=Y) hpi m' hm hn P bA bW bP bQ hb hbA hbW
  obtain ⟨δ,_⟩ := principalPD_exists g m' hm (algebraMap R Z) rfl
  have nil := (trace_transport_pd_level Z hp hn δ).2
  obtain ⟨δ',_⟩ := principalPD_exists g m' hm (algebraMap R JA) rfl
  have nil' := (trace_transport_pd_level JA hp hn δ').2
  have hcoord : ∀ i : Fin 2, P.cover.left.f P.start (![traceFrobX W,traceFrobY W] i) -
      (![traceFrobX A,traceFrobY A] i)^(p^r) ∈ I.map (algebraMap R A.CoordinateRing) := by
    intro i
    apply Ideal.Quotient.eq.mp
    fin_cases i
    · exact (congrArg (Ideal.Quotient.mk _) (P.affine P.start).1).trans P.start.property.2.1
    · exact (congrArg (Ideal.Quotient.mk _) (P.affine P.start).2).trans P.start.property.2.2
  have hcoord' : ∀ i : Fin 2, P.cover.right.f P.stop (![traceFrobT W,traceFrobZ W] i) -
      (![traceFrobT A,traceFrobZ A] i)^(p^r) ∈ I.map (algebraMap R (pdInfinityRing A)) := by
    intro i
    apply Ideal.Quotient.eq.mp
    fin_cases i
    · exact (congrArg (Ideal.Quotient.mk _) (P.infinity P.stop).1).trans P.stop.property.2.1
    · exact (congrArg (Ideal.Quotient.mk _) (P.infinity P.stop).2).trans P.stop.property.2.2

  refine TransportLiftDiagram.ofOpenPair (JA:=JA) (JW:=JW) hpi m' hm hp hn P D₁ D₂
    aA bA cA dA habA hcdA aW bW cW dW habW hcdW al ar ah au av wl wr wh wu wv f k ?_ ?_
    mata matw left right hl hr
  · rw [hf,← IsScalarTower.algebraMap_apply A.CoordinateRing X Z]
    exact transport_power_frob_unit (r:=r) I hpi nil (P.cover.left.f P.start)
      ![traceFrobX A,traceFrobY A] ![traceFrobX W,traceFrobY W] hcoord cA cW
      (by rw [IsScalarTower.algebraMap_apply A.CoordinateRing JA Z]
          exact (IsLocalization.Away.algebraMap_isUnit cA (S:=JA)).map _) cP cQ hc hcA hcW
  · rw [hk,IsScalarTower.algebraMap_apply Y JA Z,← IsScalarTower.algebraMap_apply (pdInfinityRing A) Y JA]
    apply IsUnit.map
    exact transport_power_frob_unit (r:=r) I hpi nil' (P.cover.right.f P.stop)
      ![traceFrobT A,traceFrobZ A] ![traceFrobT W,traceFrobZ W] hcoord' aA aW
      (by rw [IsScalarTower.algebraMap_apply (pdInfinityRing A) Y JA]
          exact IsLocalization.Away.algebraMap_isUnit _) aP aQ ha haA haW
#print axioms TransportLiftDiagram.ofOpenPolynomials
end Q484.Crystal
