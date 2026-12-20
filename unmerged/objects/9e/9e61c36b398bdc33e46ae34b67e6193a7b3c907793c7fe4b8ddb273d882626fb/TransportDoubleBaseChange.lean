import Q484.CrystalFull.TransportDoubleFractions
namespace Q484.Crystal
universe u
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
theorem TransportLiftDiagram.ofDoubleBaseChange
    {R RA₀ RW₀ : Type u} [CommRing R] [CommRing RA₀] [CommRing RW₀]
    [Algebra RA₀ R] [Algebra RW₀ R]
    (A₀ : WeierstrassCurve.Affine RA₀) (W₀ : WeierstrassCurve.Affine RW₀)
    [A₀.IsElliptic] [W₀.IsElliptic]
    {I : Ideal R} {g : DividedPowers I}
    {p n r : ℕ} [Fact p.Prime] (hpi : (p:R) ∈ I)
    (m' : R) (hm : I = Ideal.span {m'}) (hp : p.Prime) (hn : (p : R)^n = 0)
    (P : TraceFrobAction g (p^n) (A₀.map (algebraMap RA₀ R)) (W₀.map (algebraMap RW₀ R)) (p^r))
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
    (f : U →ₐ[R] X) (k : V →ₐ[R] Y) (l l' : S →ₐ[R] Z)
    (hl : ∀ x, l (algebraMap U S x) = algebraMap X Z (f x))
    (hr : ∀ y, l' (algebraMap V S y) = algebraMap Y Z (k y))
    (hx : l (algebraMap (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R))) S (traceFrobX (W₀.map (algebraMap RW₀ R)))) -
      l' (algebraMap (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R))) S (traceFrobX (W₀.map (algebraMap RW₀ R)))) ∈ I.map (algebraMap R Z))
    (hy : l (algebraMap (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R))) S (traceFrobY (W₀.map (algebraMap RW₀ R)))) -
      l' (algebraMap (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R))) S (traceFrobY (W₀.map (algebraMap RW₀ R)))) ∈ I.map (algebraMap R Z))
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
    (left : TransportChartFractions I (p^r)
      ![algebraMap (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) X (traceFrobX (A₀.map (algebraMap RA₀ R))),algebraMap (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) X (traceFrobY (A₀.map (algebraMap RA₀ R)))] ![al (traceFrobX (A₀.map (algebraMap RA₀ R))),al (traceFrobY (A₀.map (algebraMap RA₀ R)))]
      ![algebraMap (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R))) U (traceFrobX (W₀.map (algebraMap RW₀ R))),algebraMap (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R))) U (traceFrobY (W₀.map (algebraMap RW₀ R)))] ![wl (traceFrobX (W₀.map (algebraMap RW₀ R))),wl (traceFrobY (W₀.map (algebraMap RW₀ R)))])
    (right : TransportChartFractions I (p^r)
      ![algebraMap (pdInfinityRing (A₀.map (algebraMap RA₀ R))) Y (traceFrobT (A₀.map (algebraMap RA₀ R))),algebraMap (pdInfinityRing (A₀.map (algebraMap RA₀ R))) Y (traceFrobZ (A₀.map (algebraMap RA₀ R)))] ![ar (traceFrobT (A₀.map (algebraMap RA₀ R))),ar (traceFrobZ (A₀.map (algebraMap RA₀ R)))]
      ![algebraMap (pdInfinityRing (W₀.map (algebraMap RW₀ R))) V (traceFrobT (W₀.map (algebraMap RW₀ R))),algebraMap (pdInfinityRing (W₀.map (algebraMap RW₀ R))) V (traceFrobZ (W₀.map (algebraMap RW₀ R)))] ![wr (traceFrobT (W₀.map (algebraMap RW₀ R))),wr (traceFrobZ (W₀.map (algebraMap RW₀ R)))])
    (h₀l : let π := Ideal.Quotient.mk (I.map (algebraMap R X))
      π (f (algebraMap (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R))) U (traceFrobX (W₀.map (algebraMap RW₀ R))))) = π ((algebraMap (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) X (traceFrobX (A₀.map (algebraMap RA₀ R))))^(p^r)) ∧
      π (f (algebraMap (WeierstrassCurve.Affine.CoordinateRing (W₀.map (algebraMap RW₀ R))) U (traceFrobY (W₀.map (algebraMap RW₀ R))))) = π ((algebraMap (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) X (traceFrobY (A₀.map (algebraMap RA₀ R))))^(p^r)))
    (h₀r : let π := Ideal.Quotient.mk (I.map (algebraMap R Y))
      π (k (algebraMap (pdInfinityRing (W₀.map (algebraMap RW₀ R))) V (traceFrobT (W₀.map (algebraMap RW₀ R))))) = π ((algebraMap (pdInfinityRing (A₀.map (algebraMap RA₀ R))) Y (traceFrobT (A₀.map (algebraMap RA₀ R))))^(p^r)) ∧
      π (k (algebraMap (pdInfinityRing (W₀.map (algebraMap RW₀ R))) V (traceFrobZ (W₀.map (algebraMap RW₀ R))))) = π ((algebraMap (pdInfinityRing (A₀.map (algebraMap RA₀ R))) Y (traceFrobZ (A₀.map (algebraMap RA₀ R))))^(p^r)))
    : TransportLiftDiagram P
      ((transportLiftMatrix (traceTransportBasis A₀).equiv (traceTransportBasis A₀).equiv
        (transportDoublePull RA₀ A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀) VA₀ SA₀ UA₀ HA₀ aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀)).map (algebraMap RA₀ R))
      ((transportLiftMatrix (traceTransportBasis W₀).equiv (traceTransportBasis W₀).equiv
        (transportDoublePull RW₀ W₀.CoordinateRing (pdInfinityRing W₀) (pdAffineIntersection W₀) VW₀ SW₀ UW₀ HW₀ aW₀ bW₀ cW₀ dW₀ habW₀ hcdW₀ fW₀ gW₀ hW₀ hfW₀ hgW₀)).map (algebraMap RW₀ R))
      := by
  refine TransportLiftDiagram.ofDoubleFractions (JA:=JA) (JW:=JW) hpi m' hm hp hn P _ _
    aA bA cA dA habA hcdA aW bW cW dW habW hcdW al ar ah au av wl wr wh wu wv
    f k l l' hl hr hx hy ?_ ?_ left right h₀l h₀r
  · exact (transport_double_matrix_curve (S:=SA₀) (S' := JA) A₀ A₀ aA₀ bA₀ cA₀ dA₀ aA bA cA dA habA₀ hcdA₀ habA hcdA
      fA₀ gA₀ hA₀ hfA₀ hgA₀ al ar ah au av pA₀ qA₀ tA₀ hpA₀ hqA₀ sfA₀ sgA₀ shA₀ slA₀ smA₀ snA₀).symm
  · exact (transport_double_matrix_curve (S:=SW₀) (S' := JW) W₀ W₀ aW₀ bW₀ cW₀ dW₀ aW bW cW dW habW₀ hcdW₀ habW hcdW
      fW₀ gW₀ hW₀ hfW₀ hgW₀ wl wr wh wu wv pW₀ qW₀ tW₀ hpW₀ hqW₀ sfW₀ sgW₀ shW₀ slW₀ smW₀ snW₀).symm
#print axioms TransportLiftDiagram.ofDoubleBaseChange
end Q484.Crystal
