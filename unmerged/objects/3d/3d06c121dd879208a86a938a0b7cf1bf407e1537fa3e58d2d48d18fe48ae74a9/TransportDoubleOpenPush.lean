import Q484.CrystalFull.TransportDoubleOpenChange
namespace Q484.Crystal
open MvPolynomial
universe u
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000

private theorem transport_double_vector {B C U X : Type u}
    [CommRing B] [CommRing C] [CommRing U] [CommRing X] [Algebra B U] [Algebra C X]
    (e : B → C) (f : B → U) (g : C → X) (p : U →+* X)
    (x y : B) (x' y' : C) (hx : e x = x') (hy : e y = y')
    (hf : ∀ z, g (e z) = p (f z)) (hs : ∀ z, algebraMap C X (e z) = p (algebraMap B U z)) :
    p ∘ algebraMap B U ∘ ![x,y] = ![algebraMap C X x',algebraMap C X y'] ∧
    p ∘ ![f x,f y] = ![g x',g y'] := by
  subst x' y'
  constructor <;> funext i <;> fin_cases i <;> simp [hf,hs]

theorem TransportDoubleOpenData.ofPush
    {R RA₀ RW₀ : Type u} [CommRing R] [CommRing RA₀] [CommRing RW₀]
    [Algebra RA₀ R] [Algebra RW₀ R]
    (A₀ : WeierstrassCurve.Affine RA₀) (W₀ : WeierstrassCurve.Affine RW₀)
    [A₀.IsElliptic] [W₀.IsElliptic]
    {I : Ideal R} {p r : ℕ}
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
   {V JW U S : Type u} [CommRing V] [CommRing JW]
  [CommRing U] [CommRing S]
  [Algebra R V] [Algebra R JW]
  [Algebra R U] [Algebra R S]
  [Algebra (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R))) JW] [Algebra (pdInfinityRing (W₀.map (algebraMap RW₀ R))) JW] [Algebra V JW] [Algebra (pdAffineIntersection (W₀.map (algebraMap RW₀ R))) JW] [Algebra (pdInfinityRing (W₀.map (algebraMap RW₀ R))) V]
  [IsScalarTower R (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R))) JW] [IsScalarTower R (pdInfinityRing (W₀.map (algebraMap RW₀ R))) JW] [IsScalarTower R V JW]
  [IsScalarTower R (pdAffineIntersection (W₀.map (algebraMap RW₀ R))) JW] [IsScalarTower R (pdInfinityRing (W₀.map (algebraMap RW₀ R))) V]
  [IsScalarTower (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R))) (pdAffineIntersection (W₀.map (algebraMap RW₀ R))) JW] [IsScalarTower (pdInfinityRing (W₀.map (algebraMap RW₀ R))) (pdAffineIntersection (W₀.map (algebraMap RW₀ R))) JW] [IsScalarTower (pdInfinityRing (W₀.map (algebraMap RW₀ R))) V JW]
  [Algebra V S] [Algebra (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R))) S] [Algebra U S] [Algebra JW S] [Algebra (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R))) U]
  [IsScalarTower R V S] [IsScalarTower R (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R))) S] [IsScalarTower R U S]
  [IsScalarTower R JW S] [IsScalarTower R (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R))) U]
  [IsScalarTower V JW S] [IsScalarTower (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R))) JW S] [IsScalarTower (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R))) U S]
  (aW bW : (pdInfinityRing (W₀.map (algebraMap RW₀ R)))) (cW dW : (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R))))
  [IsLocalization.Away aW (pdAffineIntersection (W₀.map (algebraMap RW₀ R)))] [IsLocalization.Away bW V]
  [IsLocalization.Away (aW*bW) JW] [IsLocalization.Away (algebraMap (pdInfinityRing (W₀.map (algebraMap RW₀ R))) V aW) JW]
  [IsLocalization.Away cW JW] [IsLocalization.Away dW U]
  [IsLocalization.Away (cW*dW) S] [IsLocalization.Away (algebraMap (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R))) U cW) S]
    (habW : IsCoprime aW bW) (hcdW : IsCoprime cW dW)
    (al : (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) →ₐ[R] X) (ar : pdInfinityRing (A₀.map (algebraMap RA₀ R)) →ₐ[R] Y)
    (ah : pdAffineIntersection (A₀.map (algebraMap RA₀ R)) →ₐ[R] Z)
    (au : ∀ x, ah (algebraMap (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) (pdAffineIntersection (A₀.map (algebraMap RA₀ R))) x) = algebraMap X Z (al x))
    (av : ∀ x, ah (algebraMap (pdInfinityRing (A₀.map (algebraMap RA₀ R))) (pdAffineIntersection (A₀.map (algebraMap RA₀ R))) x) = algebraMap Y Z (ar x))
    (wl : (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R))) →ₐ[R] U) (wr : pdInfinityRing (W₀.map (algebraMap RW₀ R)) →ₐ[R] V)
    (wh : pdAffineIntersection (W₀.map (algebraMap RW₀ R)) →ₐ[R] S)
    (wu : ∀ x, wh (algebraMap (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R))) (pdAffineIntersection (W₀.map (algebraMap RW₀ R))) x) = algebraMap U S (wl x))
    (wv : ∀ x, wh (algebraMap (pdInfinityRing (W₀.map (algebraMap RW₀ R))) (pdAffineIntersection (W₀.map (algebraMap RW₀ R))) x) = algebraMap V S (wr x))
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
   {VW₀ SW₀ UW₀ HW₀ : Type u} [CommRing VW₀] [CommRing SW₀]
  [CommRing UW₀] [CommRing HW₀]
  [Algebra RW₀ VW₀] [Algebra RW₀ SW₀]
  [Algebra RW₀ UW₀] [Algebra RW₀ HW₀]
  [Algebra W₀.CoordinateRing SW₀] [Algebra (pdInfinityRing W₀) SW₀] [Algebra VW₀ SW₀] [Algebra (pdAffineIntersection W₀) SW₀] [Algebra (pdInfinityRing W₀) VW₀]
  [IsScalarTower RW₀ W₀.CoordinateRing SW₀] [IsScalarTower RW₀ (pdInfinityRing W₀) SW₀] [IsScalarTower RW₀ VW₀ SW₀]
  [IsScalarTower RW₀ (pdAffineIntersection W₀) SW₀] [IsScalarTower RW₀ (pdInfinityRing W₀) VW₀]
  [IsScalarTower W₀.CoordinateRing (pdAffineIntersection W₀) SW₀] [IsScalarTower (pdInfinityRing W₀) (pdAffineIntersection W₀) SW₀] [IsScalarTower (pdInfinityRing W₀) VW₀ SW₀]
  [Algebra VW₀ HW₀] [Algebra W₀.CoordinateRing HW₀] [Algebra UW₀ HW₀] [Algebra SW₀ HW₀] [Algebra W₀.CoordinateRing UW₀]
  [IsScalarTower RW₀ VW₀ HW₀] [IsScalarTower RW₀ W₀.CoordinateRing HW₀] [IsScalarTower RW₀ UW₀ HW₀]
  [IsScalarTower RW₀ SW₀ HW₀] [IsScalarTower RW₀ W₀.CoordinateRing UW₀]
  [IsScalarTower VW₀ SW₀ HW₀] [IsScalarTower W₀.CoordinateRing SW₀ HW₀] [IsScalarTower W₀.CoordinateRing UW₀ HW₀]
  (aW₀ bW₀ : (pdInfinityRing W₀)) (cW₀ dW₀ : W₀.CoordinateRing)
  [IsLocalization.Away aW₀ (pdAffineIntersection W₀)] [IsLocalization.Away bW₀ VW₀]
  [IsLocalization.Away (aW₀*bW₀) SW₀] [IsLocalization.Away (algebraMap (pdInfinityRing W₀) VW₀ aW₀) SW₀]
  [IsLocalization.Away cW₀ SW₀] [IsLocalization.Away dW₀ UW₀]
  [IsLocalization.Away (cW₀*dW₀) HW₀] [IsLocalization.Away (algebraMap W₀.CoordinateRing UW₀ cW₀) HW₀]
    (habW₀ : IsCoprime aW₀ bW₀) (hcdW₀ : IsCoprime cW₀ dW₀)
    (fW₀ : W₀.CoordinateRing →ₐ[RW₀] UW₀) (gW₀ : (pdInfinityRing W₀) →ₐ[RW₀] VW₀) (hW₀ : (pdAffineIntersection W₀) →ₐ[RW₀] HW₀)
    (hfW₀ : ∀ x, hW₀ (algebraMap W₀.CoordinateRing (pdAffineIntersection W₀) x) = algebraMap UW₀ HW₀ (fW₀ x))
    (hgW₀ : ∀ y, hW₀ (algebraMap (pdInfinityRing W₀) (pdAffineIntersection W₀) y) = algebraMap VW₀ HW₀ (gW₀ y))
  [Algebra RW₀ U] [Algebra RW₀ V] [Algebra RW₀ S]
  [IsScalarTower RW₀ R U] [IsScalarTower RW₀ R V] [IsScalarTower RW₀ R S]
    (pW₀ : UW₀ →ₐ[RW₀] U) (qW₀ : VW₀ →ₐ[RW₀] V) (tW₀ : HW₀ →ₐ[RW₀] S)
    (hpW₀ : ∀ x, tW₀ (algebraMap UW₀ HW₀ x) = algebraMap U S (pW₀ x))
    (hqW₀ : ∀ y, tW₀ (algebraMap VW₀ HW₀ y) = algebraMap V S (qW₀ y))
    (sfW₀ : ∀ x, wl ((traceCurveExtension W₀ R).affine x) = pW₀ (fW₀ x)) (sgW₀ : ∀ y, wr ((traceCurveExtension W₀ R).infinity y) = qW₀ (gW₀ y))
    (shW₀ : ∀ z, wh ((traceCurveExtension W₀ R).both z) = tW₀ (hW₀ z))
    (slW₀ : ∀ x, algebraMap (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R))) U ((traceCurveExtension W₀ R).affine x) = pW₀ (algebraMap W₀.CoordinateRing UW₀ x))
    (smW₀ : ∀ y, algebraMap (pdInfinityRing (W₀.map (algebraMap RW₀ R))) V ((traceCurveExtension W₀ R).infinity y) = qW₀ (algebraMap (pdInfinityRing W₀) VW₀ y))
    (snW₀ : ∀ z, algebraMap JW S (algebraMap (pdAffineIntersection (W₀.map (algebraMap RW₀ R))) JW ((traceCurveExtension W₀ R).both z)) = tW₀ (algebraMap SW₀ HW₀ (algebraMap (pdAffineIntersection W₀) SW₀ z)))
    (aP aQ : MvPolynomial (Fin 2) R)
    (ha : ∀ j, aQ.coeff j - (aP.coeff j)^(p^r) ∈ I)
    (haA : eval₂ (algebraMap R (pdInfinityRing (A₀.map (algebraMap RA₀ R)))) ![traceFrobT (A₀.map (algebraMap RA₀ R)),traceFrobZ (A₀.map (algebraMap RA₀ R))] aP = aA)
    (haW : eval₂ (algebraMap R (pdInfinityRing (W₀.map (algebraMap RW₀ R)))) ![traceFrobT (W₀.map (algebraMap RW₀ R)),traceFrobZ (W₀.map (algebraMap RW₀ R))] aQ = aW)
    (bP bQ : MvPolynomial (Fin 2) R)
    (hb : ∀ j, bQ.coeff j - (bP.coeff j)^(p^r) ∈ I)
    (hbA : eval₂ (algebraMap R (pdInfinityRing (A₀.map (algebraMap RA₀ R)))) ![traceFrobT (A₀.map (algebraMap RA₀ R)),traceFrobZ (A₀.map (algebraMap RA₀ R))] bP = bA)
    (hbW : eval₂ (algebraMap R (pdInfinityRing (W₀.map (algebraMap RW₀ R)))) ![traceFrobT (W₀.map (algebraMap RW₀ R)),traceFrobZ (W₀.map (algebraMap RW₀ R))] bQ = bW)
    (cP cQ : MvPolynomial (Fin 2) R)
    (hc : ∀ j, cQ.coeff j - (cP.coeff j)^(p^r) ∈ I)
    (hcA : eval₂ (algebraMap R (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R)))) ![traceFrobX (A₀.map (algebraMap RA₀ R)),traceFrobY (A₀.map (algebraMap RA₀ R))] cP = cA)
    (hcW : eval₂ (algebraMap R (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R)))) ![traceFrobX (W₀.map (algebraMap RW₀ R)),traceFrobY (W₀.map (algebraMap RW₀ R))] cQ = cW)
    (dP dQ : MvPolynomial (Fin 2) R)
    (hd : ∀ j, dQ.coeff j - (dP.coeff j)^(p^r) ∈ I)
    (hdA : eval₂ (algebraMap R (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R)))) ![traceFrobX (A₀.map (algebraMap RA₀ R)),traceFrobY (A₀.map (algebraMap RA₀ R))] dP = dA)
    (hdW : eval₂ (algebraMap R (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R)))) ![traceFrobX (W₀.map (algebraMap RW₀ R)),traceFrobY (W₀.map (algebraMap RW₀ R))] dQ = dW)
    (left : TransportChartFractions I (p^r)
      (pA₀.toRingHom ∘ algebraMap A₀.CoordinateRing UA₀ ∘ ![traceFrobX A₀, traceFrobY A₀])
      (pA₀.toRingHom ∘ ![fA₀ (traceFrobX A₀), fA₀ (traceFrobY A₀)])
      (pW₀.toRingHom ∘ algebraMap W₀.CoordinateRing UW₀ ∘ ![traceFrobX W₀, traceFrobY W₀])
      (pW₀.toRingHom ∘ ![fW₀ (traceFrobX W₀), fW₀ (traceFrobY W₀)]))
    (right : TransportChartFractions I (p^r)
      (qA₀.toRingHom ∘ algebraMap (pdInfinityRing A₀) VA₀ ∘ ![traceFrobT A₀, traceFrobZ A₀])
      (qA₀.toRingHom ∘ ![gA₀ (traceFrobT A₀), gA₀ (traceFrobZ A₀)])
      (qW₀.toRingHom ∘ algebraMap (pdInfinityRing W₀) VW₀ ∘ ![traceFrobT W₀, traceFrobZ W₀])
      (qW₀.toRingHom ∘ ![gW₀ (traceFrobT W₀), gW₀ (traceFrobZ W₀)]))
    : TransportDoubleOpenData I (A₀.map (algebraMap RA₀ R)) (W₀.map (algebraMap RW₀ R)) p r
      ((transportLiftMatrix (traceTransportBasis A₀).equiv (traceTransportBasis A₀).equiv
        (transportDoublePull RA₀ A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀) VA₀ SA₀ UA₀ HA₀ aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀)).map (algebraMap RA₀ R))
      ((transportLiftMatrix (traceTransportBasis W₀).equiv (traceTransportBasis W₀).equiv
        (transportDoublePull RW₀ W₀.CoordinateRing (pdInfinityRing W₀) (pdAffineIntersection W₀) VW₀ SW₀ UW₀ HW₀ aW₀ bW₀ cW₀ dW₀ habW₀ hcdW₀ fW₀ gW₀ hW₀ hfW₀ hgW₀)).map (algebraMap RW₀ R))
      := by
  obtain ⟨eA,hA⟩ := transport_double_vector (traceCurveExtension A₀ R).affine fA₀ al pA₀.toRingHom
    _ _ _ _ (traceCurveExtension A₀ R).x (traceCurveExtension A₀ R).y sfA₀ slA₀
  obtain ⟨iA,jA⟩ := transport_double_vector (traceCurveExtension A₀ R).infinity gA₀ ar qA₀.toRingHom
    _ _ _ _ (traceCurveExtension A₀ R).t (traceCurveExtension A₀ R).z sgA₀ smA₀
  obtain ⟨eW,hW⟩ := transport_double_vector (traceCurveExtension W₀ R).affine fW₀ wl pW₀.toRingHom
    _ _ _ _ (traceCurveExtension W₀ R).x (traceCurveExtension W₀ R).y sfW₀ slW₀
  obtain ⟨iW,jW⟩ := transport_double_vector (traceCurveExtension W₀ R).infinity gW₀ wr qW₀.toRingHom
    _ _ _ _ (traceCurveExtension W₀ R).t (traceCurveExtension W₀ R).z sgW₀ smW₀
  rw [eA,hA,eW,hW] at left
  rw [iA,jA,iW,jW] at right
  exact TransportDoubleOpenData.ofBaseChange (JA:=JA) (JW:=JW) (SA₀:=SA₀) (SW₀:=SW₀)
      A₀ W₀ aA bA cA dA habA hcdA aW bW cW dW habW hcdW al ar ah au av wl wr wh wu wv
      aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀
      pA₀ qA₀ tA₀ hpA₀ hqA₀ sfA₀ sgA₀ shA₀ slA₀ smA₀ snA₀
      aW₀ bW₀ cW₀ dW₀ habW₀ hcdW₀ fW₀ gW₀ hW₀ hfW₀ hgW₀
      pW₀ qW₀ tW₀ hpW₀ hqW₀ sfW₀ sgW₀ shW₀ slW₀ smW₀ snW₀
      aP aQ ha haA haW bP bQ hb hbA hbW cP cQ hc hcA hcW dP dQ hd hdA hdW left right
#print axioms TransportDoubleOpenData.ofPush
end Q484.Crystal
