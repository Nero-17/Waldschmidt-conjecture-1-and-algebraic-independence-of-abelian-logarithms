import Q484.CrystalFull.TransportArrowOpenPair20
import Q484.CrystalFull.TransportReferenceOpenPair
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
theorem transportArrowPolynomials20 {p n r : ℕ} [Fact p.Prime] (hpi : (p:R) ∈ I)
    (m' : R) (hm : I = Ideal.span {m'}) (hp : p.Prime) (hn : (p : R)^n = 0)
    (P : TraceFrobAction g (p^n) A W (p^r)) {A₀ W₀ : WeierstrassCurve.Affine R} [A₀.IsElliptic] [W₀.IsElliptic] (P₀ : TraceFrobAction g (p^n) A₀ W₀ (p^r)) (D₁ D₂ : Matrix (Fin 2) (Fin 2) R)
   {Y JA X Z : Type u} [CommRing Y] [CommRing JA]
  [CommRing X] [CommRing Z]
  [Algebra R Y] [Algebra R JA]
  [Algebra R X] [Algebra R Z]
  [Algebra A₀.CoordinateRing JA] [Algebra (pdInfinityRing A₀) JA] [Algebra Y JA] [Algebra (pdAffineIntersection A₀) JA] [Algebra (pdInfinityRing A₀) Y]
  [IsScalarTower R A₀.CoordinateRing JA] [IsScalarTower R (pdInfinityRing A₀) JA] [IsScalarTower R Y JA]
  [IsScalarTower R (pdAffineIntersection A₀) JA] [IsScalarTower R (pdInfinityRing A₀) Y]
  [IsScalarTower A₀.CoordinateRing (pdAffineIntersection A₀) JA] [IsScalarTower (pdInfinityRing A₀) (pdAffineIntersection A₀) JA] [IsScalarTower (pdInfinityRing A₀) Y JA]
  [Algebra Y Z] [Algebra A₀.CoordinateRing Z] [Algebra X Z] [Algebra JA Z] [Algebra A₀.CoordinateRing X]
  [IsScalarTower R Y Z] [IsScalarTower R A₀.CoordinateRing Z] [IsScalarTower R X Z]
  [IsScalarTower R JA Z] [IsScalarTower R A₀.CoordinateRing X]
  [IsScalarTower Y JA Z] [IsScalarTower A₀.CoordinateRing JA Z] [IsScalarTower A₀.CoordinateRing X Z]
  (aA bA : (pdInfinityRing A₀)) (cA dA : A₀.CoordinateRing)
  [IsLocalization.Away aA (pdAffineIntersection A₀)] [IsLocalization.Away bA Y]
  [IsLocalization.Away (aA*bA) JA] [IsLocalization.Away (algebraMap (pdInfinityRing A₀) Y aA) JA]
  [IsLocalization.Away cA JA] [IsLocalization.Away dA X]
  [IsLocalization.Away (cA*dA) Z] [IsLocalization.Away (algebraMap A₀.CoordinateRing X cA) Z]
    (habA : IsCoprime aA bA) (hcdA : IsCoprime cA dA)
   {V JW U S : Type u} [CommRing V] [CommRing JW]
  [CommRing U] [CommRing S]
  [Algebra R V] [Algebra R JW]
  [Algebra R U] [Algebra R S]
  [Algebra W₀.CoordinateRing JW] [Algebra (pdInfinityRing W₀) JW] [Algebra V JW] [Algebra (pdAffineIntersection W₀) JW] [Algebra (pdInfinityRing W₀) V]
  [IsScalarTower R W₀.CoordinateRing JW] [IsScalarTower R (pdInfinityRing W₀) JW] [IsScalarTower R V JW]
  [IsScalarTower R (pdAffineIntersection W₀) JW] [IsScalarTower R (pdInfinityRing W₀) V]
  [IsScalarTower W₀.CoordinateRing (pdAffineIntersection W₀) JW] [IsScalarTower (pdInfinityRing W₀) (pdAffineIntersection W₀) JW] [IsScalarTower (pdInfinityRing W₀) V JW]
  [Algebra V S] [Algebra W₀.CoordinateRing S] [Algebra U S] [Algebra JW S] [Algebra W₀.CoordinateRing U]
  [IsScalarTower R V S] [IsScalarTower R W₀.CoordinateRing S] [IsScalarTower R U S]
  [IsScalarTower R JW S] [IsScalarTower R W₀.CoordinateRing U]
  [IsScalarTower V JW S] [IsScalarTower W₀.CoordinateRing JW S] [IsScalarTower W₀.CoordinateRing U S]
  (aW bW : (pdInfinityRing W₀)) (cW dW : W₀.CoordinateRing)
  [IsLocalization.Away aW (pdAffineIntersection W₀)] [IsLocalization.Away bW V]
  [IsLocalization.Away (aW*bW) JW] [IsLocalization.Away (algebraMap (pdInfinityRing W₀) V aW) JW]
  [IsLocalization.Away cW JW] [IsLocalization.Away dW U]
  [IsLocalization.Away (cW*dW) S] [IsLocalization.Away (algebraMap W₀.CoordinateRing U cW) S]
    (habW : IsCoprime aW bW) (hcdW : IsCoprime cW dW)
    (al : A.CoordinateRing →ₐ[R] X) (ar : pdInfinityRing A →ₐ[R] Y)
    (ah : pdAffineIntersection A →ₐ[R] Z)
    (au : ∀ x, ah (algebraMap A.CoordinateRing (pdAffineIntersection A) x) = algebraMap X Z (al x))
    (av : ∀ x, ah (algebraMap (pdInfinityRing A) (pdAffineIntersection A) x) = algebraMap Y Z (ar x))
    {Lw Mw Jw : Type u}
    (w : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) U V S Lw Mw Jw)
    (iw : Lw) (jw : Mw) (realw : w.realized g (p^n))
    (aP aQ : MvPolynomial (Fin 2) R)
    (ha : ∀ j, aQ.coeff j - (aP.coeff j)^(p^r) ∈ I)
    (haA : eval₂ (algebraMap R (pdInfinityRing A₀)) ![traceFrobT A₀,traceFrobZ A₀] aP = aA)
    (haW : eval₂ (algebraMap R (pdInfinityRing W₀)) ![traceFrobT W₀,traceFrobZ W₀] aQ = aW)
    (bP bQ : MvPolynomial (Fin 2) R)
    (hb : ∀ j, bQ.coeff j - (bP.coeff j)^(p^r) ∈ I)
    (hbA : eval₂ (algebraMap R (pdInfinityRing A₀)) ![traceFrobT A₀,traceFrobZ A₀] bP = bA)
    (hbW : eval₂ (algebraMap R (pdInfinityRing W₀)) ![traceFrobT W₀,traceFrobZ W₀] bQ = bW)
    (cP cQ : MvPolynomial (Fin 2) R)
    (hc : ∀ j, cQ.coeff j - (cP.coeff j)^(p^r) ∈ I)
    (hcA : eval₂ (algebraMap R A₀.CoordinateRing) ![traceFrobX A₀,traceFrobY A₀] cP = cA)
    (hcW : eval₂ (algebraMap R W₀.CoordinateRing) ![traceFrobX W₀,traceFrobY W₀] cQ = cW)
    (dP dQ : MvPolynomial (Fin 2) R)
    (hd : ∀ j, dQ.coeff j - (dP.coeff j)^(p^r) ∈ I)
    (hdA : eval₂ (algebraMap R A₀.CoordinateRing) ![traceFrobX A₀,traceFrobY A₀] dP = dA)
    (hdW : eval₂ (algebraMap R W₀.CoordinateRing) ![traceFrobX W₀,traceFrobY W₀] dQ = dW)
    (mata : transportLiftMatrix (traceTransportBasis A).equiv ((traceTransportBasis A₀).equiv.trans (transportDoubleRefine R A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀) Y JA X Z aA bA cA dA habA hcdA))
      ((transportPureCover al ar ah au av).homologyMap PUnit.unit PUnit.unit) = D₁)
    (matw : transportLiftMatrix (traceTransportBasis W).equiv ((traceTransportBasis W₀).equiv.trans (transportDoubleRefine R W₀.CoordinateRing (pdInfinityRing W₀) (pdAffineIntersection W₀) V JW U S aW bW cW dW habW hcdW))
      (w.homologyMap iw jw) = D₂)
    (left : TransportChartFractions' I (p^r)
      ![algebraMap A₀.CoordinateRing X (traceFrobX A₀),algebraMap A₀.CoordinateRing X (traceFrobY A₀)] ![al (traceFrobX A),al (traceFrobY A)]
      ![algebraMap W₀.CoordinateRing U (traceFrobX W₀),algebraMap W₀.CoordinateRing U (traceFrobY W₀)] ![w.left.f iw (traceFrobX W),w.left.f iw (traceFrobY W)])
    (right : TransportChartFractions' I (p^r)
      ![algebraMap (pdInfinityRing A₀) Y (traceFrobT A₀),algebraMap (pdInfinityRing A₀) Y (traceFrobZ A₀)] ![ar (traceFrobT A),ar (traceFrobZ A)]
      ![algebraMap (pdInfinityRing W₀) V (traceFrobT W₀),algebraMap (pdInfinityRing W₀) V (traceFrobZ W₀)] ![w.right.f jw (traceFrobT W),w.right.f jw (traceFrobZ W)])
    : P.matrix * D₁ = D₂ * P₀.matrix := by
  obtain ⟨f,hf,hl⟩ := transport_frob_left (U:=U) (X:=X) hpi m' hm hn P₀ dA dW dP dQ hd hdA hdW
  obtain ⟨k,hk,hr⟩ := transport_frob_right (U:=V) (X:=Y) hpi m' hm hn P₀ bA bW bP bQ hb hbA hbW
  obtain ⟨δ,_⟩ := principalPD_exists g m' hm (algebraMap R Z) rfl
  have nil := (trace_transport_pd_level Z hp hn δ).2
  obtain ⟨δ',_⟩ := principalPD_exists g m' hm (algebraMap R JA) rfl
  have nil' := (trace_transport_pd_level JA hp hn δ').2
  have hcoord : ∀ i : Fin 2, P₀.cover.left.f P₀.start (![traceFrobX W₀,traceFrobY W₀] i) -
      (![traceFrobX A₀,traceFrobY A₀] i)^(p^r) ∈ I.map (algebraMap R A₀.CoordinateRing) := by
    intro i
    apply Ideal.Quotient.eq.mp
    fin_cases i
    · exact (congrArg (Ideal.Quotient.mk _) (P₀.affine P₀.start).1).trans P₀.start.property.2.1
    · exact (congrArg (Ideal.Quotient.mk _) (P₀.affine P₀.start).2).trans P₀.start.property.2.2
  have hcoord' : ∀ i : Fin 2, P₀.cover.right.f P₀.stop (![traceFrobT W₀,traceFrobZ W₀] i) -
      (![traceFrobT A₀,traceFrobZ A₀] i)^(p^r) ∈ I.map (algebraMap R (pdInfinityRing A₀)) := by
    intro i
    apply Ideal.Quotient.eq.mp
    fin_cases i
    · exact (congrArg (Ideal.Quotient.mk _) (P₀.infinity P₀.stop).1).trans P₀.stop.property.2.1
    · exact (congrArg (Ideal.Quotient.mk _) (P₀.infinity P₀.stop).2).trans P₀.stop.property.2.2

  refine transportArrowOpenPair20 (JA:=JA) (JW:=JW) hpi m' hm hp hn P P₀ D₁ D₂
    aA bA cA dA habA hcdA aW bW cW dW habW hcdW al ar ah au av w iw jw realw f k ?_ ?_
    mata matw left right hl hr
  · rw [hf,← IsScalarTower.algebraMap_apply A₀.CoordinateRing X Z]
    exact transport_power_frob_unit (r:=r) I hpi nil (P₀.cover.left.f P₀.start)
      ![traceFrobX A₀,traceFrobY A₀] ![traceFrobX W₀,traceFrobY W₀] hcoord cA cW
      (by rw [IsScalarTower.algebraMap_apply A₀.CoordinateRing JA Z]
          exact (IsLocalization.Away.algebraMap_isUnit cA (S:=JA)).map _) cP cQ hc hcA hcW
  · rw [hk,IsScalarTower.algebraMap_apply Y JA Z,← IsScalarTower.algebraMap_apply (pdInfinityRing A₀) Y JA]
    apply IsUnit.map
    exact transport_power_frob_unit (r:=r) I hpi nil' (P₀.cover.right.f P₀.stop)
      ![traceFrobT A₀,traceFrobZ A₀] ![traceFrobT W₀,traceFrobZ W₀] hcoord' aA aW
      (by rw [IsScalarTower.algebraMap_apply (pdInfinityRing A₀) Y JA]
          exact IsLocalization.Away.algebraMap_isUnit _) aP aQ ha haA haW
#print axioms transportArrowPolynomials20
end Q484.Crystal

