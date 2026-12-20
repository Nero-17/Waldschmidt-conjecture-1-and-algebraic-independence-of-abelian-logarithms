import Q484.CrystalFull.TransportDoubleSourcePush
import Q484.CrystalFull.TransportPowerKillReference
namespace Q484.Crystal
open MvPolynomial
universe u
set_option maxHeartbeats 6500000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency true
theorem transport_reference_shared
    {R : Type u} [CommRing R] {I : Ideal R} (g : DividedPowers I)
    (m : R) (hm : I = Ideal.span {m}) {p n : ℕ} (hp : p.Prime) (hn : (p:R)^n = 0)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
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

    (f : W.CoordinateRing →ₐ[R] U) (k : pdInfinityRing W →ₐ[R] V)
    (hc₀ : let π := Ideal.Quotient.mk (I.map (algebraMap R S))
          let x := fun v => π (algebraMap U S (f v))
          let t := fun v => π (algebraMap V S (k v))
          t (traceFrobT W) = x (traceFrobX W) * t (traceFrobZ W) ∧
          x (traceFrobY W) * t (traceFrobZ W) = 1) :
    ∃ D₂ : Matrix (Fin 2) (Fin 2) R,
    ∀ {RA₀ : Type u} [CommRing RA₀] [Algebra RA₀ R]
    (A₀ : WeierstrassCurve.Affine RA₀) [A₀.IsElliptic] {r : ℕ}
   {Y JA X Z : Type u} [CommRing Y] [CommRing JA]
  [CommRing X] [CommRing Z]
  [Algebra R Y] [Algebra R JA]
  [Algebra R X] [Algebra R Z]
  [Algebra (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) JA] [Algebra (pdInfinityRing (A₀.map (algebraMap RA₀ R))) JA] [Algebra Y JA] [Algebra (pdAffineIntersection (A₀.map (algebraMap RA₀ R))) JA] [Algebra (pdInfinityRing (A₀.map (algebraMap RA₀ R))) Y]
  [IsScalarTower R (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) JA] [IsScalarTower R (pdInfinityRing (A₀.map (algebraMap RA₀ R))) JA] [IsScalarTower R Y JA]
  [IsScalarTower R (pdAffineIntersection (A₀.map (algebraMap RA₀ R))) JA] [IsScalarTower R (pdInfinityRing (A₀.map (algebraMap RA₀ R))) Y]
  [IsScalarTower (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) (pdAffineIntersection (A₀.map (algebraMap RA₀ R))) JA] [IsScalarTower (pdInfinityRing (A₀.map (algebraMap RA₀ R))) (pdAffineIntersection (A₀.map (algebraMap RA₀ R))) JA] [IsScalarTower (pdInfinityRing (A₀.map (algebraMap RA₀ R))) Y JA]
  [Algebra Y Z] [Algebra (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) Z] [Algebra X Z] [Algebra JA Z] [Algebra (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) X]
  [IsScalarTower R Y Z] [IsScalarTower R (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) Z] [IsScalarTower R X Z]
  [IsScalarTower R JA Z] [IsScalarTower R (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) X]
  [IsScalarTower Y JA Z] [IsScalarTower (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) JA Z] [IsScalarTower (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) X Z]
  (aA bA : (pdInfinityRing (A₀.map (algebraMap RA₀ R)))) (cA dA : (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))))
  [IsLocalization.Away aA (pdAffineIntersection (A₀.map (algebraMap RA₀ R)))] [IsLocalization.Away bA Y]
  [IsLocalization.Away (aA*bA) JA] [IsLocalization.Away (algebraMap (pdInfinityRing (A₀.map (algebraMap RA₀ R))) Y aA) JA]
  [IsLocalization.Away cA JA] [IsLocalization.Away dA X]
  [IsLocalization.Away (cA*dA) Z] [IsLocalization.Away (algebraMap (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) X cA) Z]
    (habA : IsCoprime aA bA) (hcdA : IsCoprime cA dA)
    (al : (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) →ₐ[R] X) (ar : pdInfinityRing (A₀.map (algebraMap RA₀ R)) →ₐ[R] Y)
    (ah : pdAffineIntersection (A₀.map (algebraMap RA₀ R)) →ₐ[R] Z)
    (au : ∀ x, ah (algebraMap (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) (pdAffineIntersection (A₀.map (algebraMap RA₀ R))) x) = algebraMap X Z (al x))
    (av : ∀ x, ah (algebraMap (pdInfinityRing (A₀.map (algebraMap RA₀ R))) (pdAffineIntersection (A₀.map (algebraMap RA₀ R))) x) = algebraMap Y Z (ar x))
   {VA₀ SA₀ UA₀ HA₀ : Type u} [CommRing VA₀] [CommRing SA₀]
  [CommRing UA₀] [CommRing HA₀]
  [Algebra RA₀ VA₀] [Algebra RA₀ SA₀]
  [Algebra RA₀ UA₀] [Algebra RA₀ HA₀]
  [Algebra A₀.CoordinateRing SA₀] [Algebra (pdInfinityRing A₀) SA₀] [Algebra VA₀ SA₀] [Algebra (pdAffineIntersection A₀) SA₀] [Algebra (pdInfinityRing A₀) VA₀]
  [IsScalarTower RA₀ A₀.CoordinateRing SA₀] [IsScalarTower RA₀ (pdInfinityRing A₀) SA₀] [IsScalarTower RA₀ VA₀ SA₀]
  [IsScalarTower RA₀ (pdAffineIntersection A₀) SA₀] [IsScalarTower RA₀ (pdInfinityRing A₀) VA₀]
  [IsScalarTower A₀.CoordinateRing (pdAffineIntersection A₀) SA₀] [IsScalarTower (pdInfinityRing A₀) (pdAffineIntersection A₀) SA₀] [IsScalarTower (pdInfinityRing A₀) VA₀ SA₀]
  [Algebra VA₀ HA₀] [Algebra A₀.CoordinateRing HA₀] [Algebra UA₀ HA₀] [Algebra SA₀ HA₀] [Algebra A₀.CoordinateRing UA₀]
  [IsScalarTower RA₀ VA₀ HA₀] [IsScalarTower RA₀ A₀.CoordinateRing HA₀] [IsScalarTower RA₀ UA₀ HA₀]
  [IsScalarTower RA₀ SA₀ HA₀] [IsScalarTower RA₀ A₀.CoordinateRing UA₀]
  [IsScalarTower VA₀ SA₀ HA₀] [IsScalarTower A₀.CoordinateRing SA₀ HA₀] [IsScalarTower A₀.CoordinateRing UA₀ HA₀]
  (aA₀ bA₀ : (pdInfinityRing A₀)) (cA₀ dA₀ : A₀.CoordinateRing)
  [IsLocalization.Away aA₀ (pdAffineIntersection A₀)] [IsLocalization.Away bA₀ VA₀]
  [IsLocalization.Away (aA₀*bA₀) SA₀] [IsLocalization.Away (algebraMap (pdInfinityRing A₀) VA₀ aA₀) SA₀]
  [IsLocalization.Away cA₀ SA₀] [IsLocalization.Away dA₀ UA₀]
  [IsLocalization.Away (cA₀*dA₀) HA₀] [IsLocalization.Away (algebraMap A₀.CoordinateRing UA₀ cA₀) HA₀]
    (habA₀ : IsCoprime aA₀ bA₀) (hcdA₀ : IsCoprime cA₀ dA₀)
    (fA₀ : A₀.CoordinateRing →ₐ[RA₀] UA₀) (gA₀ : (pdInfinityRing A₀) →ₐ[RA₀] VA₀) (hA₀ : (pdAffineIntersection A₀) →ₐ[RA₀] HA₀)
    (hfA₀ : ∀ x, hA₀ (algebraMap A₀.CoordinateRing (pdAffineIntersection A₀) x) = algebraMap UA₀ HA₀ (fA₀ x))
    (hgA₀ : ∀ y, hA₀ (algebraMap (pdInfinityRing A₀) (pdAffineIntersection A₀) y) = algebraMap VA₀ HA₀ (gA₀ y))
  [Algebra RA₀ X] [Algebra RA₀ Y] [Algebra RA₀ Z]
  [IsScalarTower RA₀ R X] [IsScalarTower RA₀ R Y] [IsScalarTower RA₀ R Z]
    (pA₀ : UA₀ →ₐ[RA₀] X) (qA₀ : VA₀ →ₐ[RA₀] Y) (tA₀ : HA₀ →ₐ[RA₀] Z)
    (hpA₀ : ∀ x, tA₀ (algebraMap UA₀ HA₀ x) = algebraMap X Z (pA₀ x))
    (hqA₀ : ∀ y, tA₀ (algebraMap VA₀ HA₀ y) = algebraMap Y Z (qA₀ y))
    (sfA₀ : ∀ x, al ((traceCurveExtension A₀ R).affine x) = pA₀ (fA₀ x)) (sgA₀ : ∀ y, ar ((traceCurveExtension A₀ R).infinity y) = qA₀ (gA₀ y))
    (shA₀ : ∀ z, ah ((traceCurveExtension A₀ R).both z) = tA₀ (hA₀ z))
    (slA₀ : ∀ x, algebraMap (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) X ((traceCurveExtension A₀ R).affine x) = pA₀ (algebraMap A₀.CoordinateRing UA₀ x))
    (smA₀ : ∀ y, algebraMap (pdInfinityRing (A₀.map (algebraMap RA₀ R))) Y ((traceCurveExtension A₀ R).infinity y) = qA₀ (algebraMap (pdInfinityRing A₀) VA₀ y))
    (snA₀ : ∀ z, algebraMap JA Z (algebraMap (pdAffineIntersection (A₀.map (algebraMap RA₀ R))) JA ((traceCurveExtension A₀ R).both z)) = tA₀ (algebraMap SA₀ HA₀ (algebraMap (pdAffineIntersection A₀) SA₀ z)))
    (aP aQ : MvPolynomial (Fin 2) R)
    (ha : ∀ j, aQ.coeff j - (aP.coeff j)^(p^r) ∈ I)
    (haA : eval₂ (algebraMap R (pdInfinityRing (A₀.map (algebraMap RA₀ R)))) ![traceFrobT (A₀.map (algebraMap RA₀ R)),traceFrobZ (A₀.map (algebraMap RA₀ R))] aP = aA)
    (haW : eval₂ (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] aQ = aW)
    (bP bQ : MvPolynomial (Fin 2) R)
    (hb : ∀ j, bQ.coeff j - (bP.coeff j)^(p^r) ∈ I)
    (hbA : eval₂ (algebraMap R (pdInfinityRing (A₀.map (algebraMap RA₀ R)))) ![traceFrobT (A₀.map (algebraMap RA₀ R)),traceFrobZ (A₀.map (algebraMap RA₀ R))] bP = bA)
    (hbW : eval₂ (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] bQ = bW)
    (cP cQ : MvPolynomial (Fin 2) R)
    (hc : ∀ j, cQ.coeff j - (cP.coeff j)^(p^r) ∈ I)
    (hcA : eval₂ (algebraMap R (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R)))) ![traceFrobX (A₀.map (algebraMap RA₀ R)),traceFrobY (A₀.map (algebraMap RA₀ R))] cP = cA)
    (hcW : eval₂ (algebraMap R W.CoordinateRing) ![traceFrobX W,traceFrobY W] cQ = cW)
    (dP dQ : MvPolynomial (Fin 2) R)
    (hd : ∀ j, dQ.coeff j - (dP.coeff j)^(p^r) ∈ I)
    (hdA : eval₂ (algebraMap R (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R)))) ![traceFrobX (A₀.map (algebraMap RA₀ R)),traceFrobY (A₀.map (algebraMap RA₀ R))] dP = dA)
    (hdW : eval₂ (algebraMap R W.CoordinateRing) ![traceFrobX W,traceFrobY W] dQ = dW)
    (left : TransportChartFractions' I (p^r)
      (pA₀.toRingHom ∘ algebraMap A₀.CoordinateRing UA₀ ∘ ![traceFrobX A₀, traceFrobY A₀])
      (pA₀.toRingHom ∘ ![fA₀ (traceFrobX A₀), fA₀ (traceFrobY A₀)])
      ![algebraMap W.CoordinateRing U (traceFrobX W),algebraMap W.CoordinateRing U (traceFrobY W)] ![f (traceFrobX W),f (traceFrobY W)])
    (right : TransportChartFractions' I (p^r)
      (qA₀.toRingHom ∘ algebraMap (pdInfinityRing A₀) VA₀ ∘ ![traceFrobT A₀, traceFrobZ A₀])
      (qA₀.toRingHom ∘ ![gA₀ (traceFrobT A₀), gA₀ (traceFrobZ A₀)])
      ![algebraMap (pdInfinityRing W) V (traceFrobT W),algebraMap (pdInfinityRing W) V (traceFrobZ W)] ![k (traceFrobT W),k (traceFrobZ W)]),
    TransportDoubleSource g n (A₀.map (algebraMap RA₀ R)) W p r
      ((transportLiftMatrix (traceTransportBasis A₀).equiv (traceTransportBasis A₀).equiv
        (transportDoublePull RA₀ A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀) VA₀ SA₀ UA₀ HA₀ aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀)).map (algebraMap RA₀ R))
      D₂ := by
  obtain ⟨w,hw,hl,hr⟩ := transport_power_reference (S:=S) g m hm hp hn W f k hc₀
  refine ⟨transportLiftMatrix (traceTransportBasis W).equiv
    ((traceTransportBasis W).equiv.trans (transportDoubleRefine R W.CoordinateRing (pdInfinityRing W)
      (pdAffineIntersection W) V JW U S aW bW cW dW habW hcdW))
    (w.homologyMap PUnit.unit PUnit.unit),?_⟩
  intro RA₀ _ _ A₀ _ r Y JA X Z
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ aA bA cA dA _ _ _ _ _ _ _ _ habA hcdA al ar ah au av
  intro VA₀ SA₀ UA₀ HA₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ aA₀ bA₀ cA₀ dA₀ _ _ _ _ _ _ _ _ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀
  intro _ _ _ _ _ _ pA₀ qA₀ tA₀ hpA₀ hqA₀ sfA₀ sgA₀ shA₀ slA₀ smA₀ snA₀
  intro aP aQ ha haA haW bP bQ hb hbA hbW cP cQ hc hcA hcW dP dQ hd hdA hdW left right
  rw [← hl] at left
  rw [← hr] at right
  exact TransportDoubleSource.ofPush (JA:=JA) (JW:=JW) (SA₀:=SA₀)
      A₀ W aA bA cA dA habA hcdA aW bW cW dW habW hcdW al ar ah au av w PUnit.unit PUnit.unit hw _ rfl
      aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀
      pA₀ qA₀ tA₀ hpA₀ hqA₀ sfA₀ sgA₀ shA₀ slA₀ smA₀ snA₀
      aP aQ ha haA haW bP bQ hb hbA hbW cP cQ hc hcA hcW dP dQ hd hdA hdW left right
#print axioms transport_reference_shared
end Q484.Crystal
