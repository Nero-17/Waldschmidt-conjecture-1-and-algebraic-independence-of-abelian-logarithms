import Q484.CrystalFull.TransportSourceLocal
import Q484.CrystalFull.TransportSourceMaps
namespace Q484.Crystal
universe u
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency true

theorem transport_torsor_base_map24
    {R RA₀ : Type u} [CommRing R] [CommRing RA₀] [Algebra RA₀ R]
    (A₀ : WeierstrassCurve.Affine RA₀)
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
  [Algebra RA₀ X] [Algebra RA₀ Y] [Algebra RA₀ Z]
  [IsScalarTower RA₀ R X] [IsScalarTower RA₀ R Y] [IsScalarTower RA₀ R Z]
    (hb : (traceCurveExtension A₀ R).infinity bA₀ = bA)
    (hc : (traceCurveExtension A₀ R).affine cA₀ = cA)
    (hd : (traceCurveExtension A₀ R).affine dA₀ = dA)
    (W : WeierstrassCurve.Affine RA₀)
    (f : W.CoordinateRing →ₐ[RA₀] UA₀) (g : pdInfinityRing W →ₐ[RA₀] VA₀)
    (h : pdAffineIntersection W →ₐ[RA₀] HA₀)
    (hf : ∀ x, h (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = algebraMap UA₀ HA₀ (f x))
    (hg : ∀ y, h (traceTransportOverlapMap W y) = algebraMap VA₀ HA₀ (g y)) :
    ∃ (pA₀ : UA₀ →ₐ[RA₀] X) (qA₀ : VA₀ →ₐ[RA₀] Y) (tA₀ : HA₀ →ₐ[RA₀] Z),
    (∀ x, tA₀ (algebraMap UA₀ HA₀ x) = algebraMap X Z (pA₀ x)) ∧
    (∀ y, tA₀ (algebraMap VA₀ HA₀ y) = algebraMap Y Z (qA₀ y)) ∧
    (∀ x, algebraMap (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) X ((traceCurveExtension A₀ R).affine x) = pA₀ (algebraMap A₀.CoordinateRing UA₀ x)) ∧
    (∀ y, algebraMap (pdInfinityRing (A₀.map (algebraMap RA₀ R))) Y ((traceCurveExtension A₀ R).infinity y) = qA₀ (algebraMap (pdInfinityRing A₀) VA₀ y)) ∧
    (∀ z, algebraMap JA Z (algebraMap (pdAffineIntersection (A₀.map (algebraMap RA₀ R))) JA ((traceCurveExtension A₀ R).both z)) = tA₀ (algebraMap SA₀ HA₀ (algebraMap (pdAffineIntersection A₀) SA₀ z))) ∧
    (∃ (al : (W.map (algebraMap RA₀ R)).CoordinateRing →ₐ[R] X)
      (ar : pdInfinityRing (W.map (algebraMap RA₀ R)) →ₐ[R] Y)
      (ah : pdAffineIntersection (W.map (algebraMap RA₀ R)) →ₐ[R] Z),
    (∀ x, ah (algebraMap (W.map (algebraMap RA₀ R)).CoordinateRing
      (pdAffineIntersection (W.map (algebraMap RA₀ R))) x) = algebraMap X Z (al x)) ∧
    (∀ y, ah (traceTransportOverlapMap (W.map (algebraMap RA₀ R)) y) = algebraMap Y Z (ar y)) ∧
    (∀ x, al ((traceCurveExtension W R).affine x) = pA₀ (f x)) ∧
    (∀ y, ar ((traceCurveExtension W R).infinity y) = qA₀ (g y)) ∧
    (∀ z, ah ((traceCurveExtension W R).both z) = tA₀ (h z))) := by
  obtain ⟨p,q,t,hp,hq,sl,sm,sn⟩ := transport_source_shared (JA:=JA) (SA₀:=SA₀)
    (X:=X) (Y:=Y) (Z:=Z) (UA₀:=UA₀) (VA₀:=VA₀) (HA₀:=HA₀)
    A₀ aA bA cA dA aA₀ bA₀ cA₀ dA₀ hb hc hd
  exact ⟨p,q,t,hp,hq,sl,sm,sn,transport_source_maps (S:=R) W f g h hf hg p q t hp hq⟩
#print axioms transport_torsor_base_map24
end Q484.Crystal
