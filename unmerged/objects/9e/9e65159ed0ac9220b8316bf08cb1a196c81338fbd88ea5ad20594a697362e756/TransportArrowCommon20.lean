import Q484.CrystalFull.TransportArrowPolynomials20
import Q484.CrystalFull.TransportPowerKillReference
namespace Q484.Crystal
open MvPolynomial
set_option backward.isDefEq.respectTransparency true
universe u
set_option maxHeartbeats 7000000
variable {R : Type u} [CommRing R] {I : Ideal R} {g : DividedPowers I}
    {W W₀ : WeierstrassCurve.Affine R} [W.IsElliptic] [W₀.IsElliptic] 
theorem transportArrowCommon20 {p n r : ℕ} [Fact p.Prime] (hpi : (p:R) ∈ I)
    (m' : R) (hm : I = Ideal.span {m'}) (hp : p.Prime) (hn : (p : R)^n = 0)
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
    (wl : W.CoordinateRing →ₐ[R] U) (wr : pdInfinityRing W →ₐ[R] V)
    (hcw : let π := Ideal.Quotient.mk (I.map (algebraMap R S))
           let x := fun v => π (algebraMap U S (wl v))
           let t := fun v => π (algebraMap V S (wr v))
           t (traceFrobT W) = x (traceFrobX W) * t (traceFrobZ W) ∧
           x (traceFrobY W) * t (traceFrobZ W) = 1) :
    ∃ D₂ : Matrix (Fin 2) (Fin 2) R, ∀
    (A A₀ : WeierstrassCurve.Affine R) [A.IsElliptic] [A₀.IsElliptic]
    (P : TraceFrobAction g (p^n) A W (p^r)) (P₀ : TraceFrobAction g (p^n) A₀ W₀ (p^r))
    (D₁ : Matrix (Fin 2) (Fin 2) R)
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
    (al : A.CoordinateRing →ₐ[R] X) (ar : pdInfinityRing A →ₐ[R] Y)
    (ah : pdAffineIntersection A →ₐ[R] Z)
    (au : ∀ x, ah (algebraMap A.CoordinateRing (pdAffineIntersection A) x) = algebraMap X Z (al x))
    (av : ∀ x, ah (algebraMap (pdInfinityRing A) (pdAffineIntersection A) x) = algebraMap Y Z (ar x))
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
    (left : TransportChartFractions' I (p^r)
      ![algebraMap A₀.CoordinateRing X (traceFrobX A₀),algebraMap A₀.CoordinateRing X (traceFrobY A₀)] ![al (traceFrobX A),al (traceFrobY A)]
      ![algebraMap W₀.CoordinateRing U (traceFrobX W₀),algebraMap W₀.CoordinateRing U (traceFrobY W₀)] ![wl (traceFrobX W),wl (traceFrobY W)])
    (right : TransportChartFractions' I (p^r)
      ![algebraMap (pdInfinityRing A₀) Y (traceFrobT A₀),algebraMap (pdInfinityRing A₀) Y (traceFrobZ A₀)] ![ar (traceFrobT A),ar (traceFrobZ A)]
      ![algebraMap (pdInfinityRing W₀) V (traceFrobT W₀),algebraMap (pdInfinityRing W₀) V (traceFrobZ W₀)] ![wr (traceFrobT W),wr (traceFrobZ W)])
    , P.matrix * D₁ = D₂ * P₀.matrix := by
  obtain ⟨w,realw,ewl,ewr⟩ := transport_power_reference (S:=S) g m' hm hp hn W wl wr hcw
  refine ⟨transportLiftMatrix (traceTransportBasis W).equiv
    ((traceTransportBasis W₀).equiv.trans
      (transportDoubleRefine R W₀.CoordinateRing (pdInfinityRing W₀) (pdAffineIntersection W₀)
        V JW U S aW bW cW dW habW hcdW))
    (w.homologyMap PUnit.unit PUnit.unit),?_⟩
  intro A A₀ _ _ P P₀ D₁
  intro Y JA X Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ aA bA cA dA _ _ _ _ _ _ _ _ habA hcdA al ar ah au av
  intro aP aQ ha haA haW bP bQ hb hbA hbW cP cQ hc hcA hcW dP dQ hd hdA hdW mata left right
  refine transportArrowPolynomials20 (JA:=JA) (JW:=JW) hpi m' hm hp hn P P₀ D₁ _
    aA bA cA dA habA hcdA aW bW cW dW habW hcdW al ar ah au av w PUnit.unit PUnit.unit realw
    aP aQ ha haA haW bP bQ hb hbA hbW cP cQ hc hcA hcW dP dQ hd hdA hdW mata rfl ?_ ?_
  · rw [ewl]
    exact left
  · rw [ewr]
    exact right
#print axioms transportArrowCommon20
end Q484.Crystal
