import Q484.CrystalFull.TransportTorsorPair23
import Q484.CrystalFull.TransportTorsorBasis23
namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial Filter IsLocalRing
universe u
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency true

theorem torsorArmBasis23 {R : Type u} [CommRing R] {I : Ideal R}
    {W W₀ : WeierstrassCurve.Affine R} [W.IsElliptic] [W₀.IsElliptic]
    {U V : Type u} [CommRing U] [CommRing V] [Algebra R U] [Algebra R V]
    [Algebra W₀.CoordinateRing U] [Algebra (pdInfinityRing W₀) V]
    (aW bW : pdInfinityRing W₀) (cW dW : W₀.CoordinateRing)
    (L : W.CoordinateRing →ₐ[R] U ⧸ I.map (algebraMap R U))
    (H : pdInfinityRing W →ₐ[R] V ⧸ I.map (algebraMap R V))
    (q : ℕ) (u v : Fin 4 → MvPolynomial (Fin 2) R)
    {O : Type u} [CommRing O] [Algebra O R] (C : WeierstrassCurve.Affine O) [C.IsElliptic] (A₀ : WeierstrassCurve.Affine R) [A₀.IsElliptic]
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
    (al : (C.map (algebraMap O R)).CoordinateRing →ₐ[R] X) (ar : pdInfinityRing (C.map (algebraMap O R)) →ₐ[R] Y)
    (ah : pdAffineIntersection (C.map (algebraMap O R)) →ₐ[R] Z)
    (au : ∀ x, ah (algebraMap (C.map (algebraMap O R)).CoordinateRing (pdAffineIntersection (C.map (algebraMap O R))) x) = algebraMap X Z (al x))
    (av : ∀ x, ah (algebraMap (pdInfinityRing (C.map (algebraMap O R))) (pdAffineIntersection (C.map (algebraMap O R))) x) = algebraMap Y Z (ar x))
    (haA : eval₂ (algebraMap R (pdInfinityRing A₀)) ![traceFrobT A₀,traceFrobZ A₀] (u 0) = aA)
    (haW : eval₂ (algebraMap R (pdInfinityRing W₀)) ![traceFrobT W₀,traceFrobZ W₀] (v 0) = aW)
    (hbA : eval₂ (algebraMap R (pdInfinityRing A₀)) ![traceFrobT A₀,traceFrobZ A₀] (u 1) = bA)
    (hbW : eval₂ (algebraMap R (pdInfinityRing W₀)) ![traceFrobT W₀,traceFrobZ W₀] (v 1) = bW)
    (hcA : eval₂ (algebraMap R A₀.CoordinateRing) ![traceFrobX A₀,traceFrobY A₀] (u 2) = cA)
    (hcW : eval₂ (algebraMap R W₀.CoordinateRing) ![traceFrobX W₀,traceFrobY W₀] (v 2) = cW)
    (hdA : eval₂ (algebraMap R A₀.CoordinateRing) ![traceFrobX A₀,traceFrobY A₀] (u 3) = dA)
    (hdW : eval₂ (algebraMap R W₀.CoordinateRing) ![traceFrobX W₀,traceFrobY W₀] (v 3) = dW)
    (h₀ : (transportPureCover al ar ah au av).homologyMap PUnit.unit PUnit.unit
      ((traceCurveExtension C R).map ((traceTransportBasis C).equiv (1,0))) =
      (transportDoubleRefine R A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀)
        Y JA X Z aA bA cA dA habA hcdA) ((traceTransportBasis A₀).equiv (D₁ 0 0,D₁ 0 1)))
    (h₁ : (transportPureCover al ar ah au av).homologyMap PUnit.unit PUnit.unit
      ((traceCurveExtension C R).map ((traceTransportBasis C).equiv (0,1))) =
      (transportDoubleRefine R A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀)
        Y JA X Z aA bA cA dA habA hcdA) ((traceTransportBasis A₀).equiv (D₁ 1 0,D₁ 1 1)))
    (left : transportResidueFraction23 I q
      ![algebraMap A₀.CoordinateRing X (traceFrobX A₀),algebraMap A₀.CoordinateRing X (traceFrobY A₀)] ![al (traceFrobX (C.map (algebraMap O R))),al (traceFrobY (C.map (algebraMap O R)))]
      ![algebraMap W₀.CoordinateRing U (traceFrobX W₀),algebraMap W₀.CoordinateRing U (traceFrobY W₀)] (traceFrobX W) (traceFrobY W) L)
    (right : transportResidueFraction23 I q
      ![algebraMap (pdInfinityRing A₀) Y (traceFrobT A₀),algebraMap (pdInfinityRing A₀) Y (traceFrobZ A₀)] ![ar (traceFrobT (C.map (algebraMap O R))),ar (traceFrobZ (C.map (algebraMap O R)))]
      ![algebraMap (pdInfinityRing W₀) V (traceFrobT W₀),algebraMap (pdInfinityRing W₀) V (traceFrobZ W₀)] (traceFrobT W) (traceFrobZ W) H)
    : torsorArm23 aW bW cW dW L H q u v (C.map (algebraMap O R)) A₀ D₁ := by
  intro result applyArm
  refine applyArm (JA:=JA) aA bA cA dA habA hcdA al ar ah au av
    haA haW hbA hbW hcA hcW hdA hdW ?_ left right
  exact torsorBasis23 C A₀
    (transportDoubleRefine R A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀)
      Y JA X Z aA bA cA dA habA hcdA)
    ((transportPureCover al ar ah au av).homologyMap PUnit.unit PUnit.unit) D₁ h₀ h₁
#print axioms torsorArmBasis23
end Q484.CrystalFull
