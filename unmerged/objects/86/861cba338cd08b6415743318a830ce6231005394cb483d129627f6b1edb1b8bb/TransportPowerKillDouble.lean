import Q484.CrystalFull.TransportDoubleMatrixCurve
import Q484.CrystalFull.TransportLiftSquareRefine
import Q484.CrystalFull.TransportPowerKillPure
namespace Q484.Crystal
set_option backward.isDefEq.respectTransparency true
universe u
set_option maxHeartbeats 7000000
variable {R : Type u} [CommRing R] {I : Ideal R} {g : DividedPowers I}
    {W A : WeierstrassCurve.Affine R} [W.IsElliptic] [A.IsElliptic] {q : ℕ}
theorem TransportLiftDiagram.ofDoubleCharts {p n : ℕ}
    (m' : R) (hm : I = Ideal.span {m'}) (hp : p.Prime) (hn : (p : R)^n = 0)
    (P : TraceFrobAction g (p^n) A W q) (D₁ D₂ : Matrix (Fin 2) (Fin 2) R)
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
    {D E F : Type u} (b : PrimitiveCover R U V S X Y Z D E F)
    (v : D) (t : E) (hb : b.realized g (p^n))
    (mata : transportLiftMatrix (traceTransportBasis A).equiv ((traceTransportBasis A).equiv.trans (transportDoubleRefine R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) Y JA X Z aA bA cA dA habA hcdA))
      ((transportPureCover al ar ah au av).homologyMap PUnit.unit PUnit.unit) = D₁)
    (matw : transportLiftMatrix (traceTransportBasis W).equiv ((traceTransportBasis W).equiv.trans (transportDoubleRefine R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) V JW U S aW bW cW dW habW hcdW))
      ((transportPureCover wl wr wh wu wv).homologyMap PUnit.unit PUnit.unit) = D₂)
    (hl : let π := Ideal.Quotient.mk (I.map (algebraMap R X))
      π (b.left.f v (wl (traceFrobX W))) = π ((al (traceFrobX A))^q) ∧
      π (b.left.f v (wl (traceFrobY W))) = π ((al (traceFrobY A))^q))
    (hr : let π := Ideal.Quotient.mk (I.map (algebraMap R Y))
      π (b.right.f t (wr (traceFrobT W))) = π ((ar (traceFrobT A))^q) ∧
      π (b.right.f t (wr (traceFrobZ W))) = π ((ar (traceFrobZ A))^q))
    (h₀l : let π := Ideal.Quotient.mk (I.map (algebraMap R X))
      π (b.left.f v (algebraMap W.CoordinateRing U (traceFrobX W))) = π ((algebraMap A.CoordinateRing X (traceFrobX A))^q) ∧
      π (b.left.f v (algebraMap W.CoordinateRing U (traceFrobY W))) = π ((algebraMap A.CoordinateRing X (traceFrobY A))^q))
    (h₀r : let π := Ideal.Quotient.mk (I.map (algebraMap R Y))
      π (b.right.f t (algebraMap (pdInfinityRing W) V (traceFrobT W))) = π ((algebraMap (pdInfinityRing A) Y (traceFrobT A))^q) ∧
      π (b.right.f t (algebraMap (pdInfinityRing W) V (traceFrobZ W))) = π ((algebraMap (pdInfinityRing A) Y (traceFrobZ A))^q))
    : TransportLiftDiagram P D₁ D₂ := by
  have hz : ((p^n : ℕ) : R) = 0 := by rw [Nat.cast_pow,hn]
  have ha := transport_pure_realized_principal al ar ah au av g m' hm (pow_pos hp.pos n) hz
  have hw := transport_pure_realized_principal wl wr wh wu wv g m' hm (pow_pos hp.pos n) hz
  obtain ⟨ha₀,ma⟩ := transport_double_pure (S:=JA) aA bA cA dA habA hcdA _ ha (traceTransportBasis A).equiv
  obtain ⟨hw₀,mw⟩ := transport_double_pure (S:=JW) aW bW cW dW habW hcdW _ hw (traceTransportBasis W).equiv
  refine TransportLiftDiagram.ofCoordinates m' hm hp hn P D₁ D₂
    (transportPureCover al ar ah au av) (transportPureCover wl wr wh wu wv) b
    PUnit.unit PUnit.unit PUnit.unit PUnit.unit v t ha hw hb
    ((traceTransportBasis W).equiv.trans (transportDoubleRefine R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) V JW U S aW bW cW dW habW hcdW))
    ((traceTransportBasis A).equiv.trans (transportDoubleRefine R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) Y JA X Z aA bA cA dA habA hcdA))
    _ _ PUnit.unit PUnit.unit PUnit.unit PUnit.unit ha₀ hw₀ ma mw mata matw ?_ ?_
  · exact TransportPowerCoordinates.ofOverlap (transportPureCover al ar ah au av)
      PUnit.unit PUnit.unit PUnit.unit rfl rfl _ _ hl hr
  · exact TransportPowerCoordinates.ofOverlap
      (transportDoubleCover (R:=R) (B:=A.CoordinateRing) (C:=pdInfinityRing A) (T:=pdAffineIntersection A)
        (S:=JA) (U:=X) (V:=Y) (H:=Z))
      PUnit.unit PUnit.unit PUnit.unit rfl rfl _ _ h₀l h₀r
#print axioms TransportLiftDiagram.ofDoubleCharts
end Q484.Crystal
