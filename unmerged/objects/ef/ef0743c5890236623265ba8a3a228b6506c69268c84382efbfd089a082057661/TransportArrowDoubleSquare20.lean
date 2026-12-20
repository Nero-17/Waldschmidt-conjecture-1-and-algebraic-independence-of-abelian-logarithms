import Q484.CrystalFull.TransportArrowCoordinates20
import Q484.CrystalFull.TransportDoubleMatrixCurve
import Q484.CrystalFull.TransportLiftSquareRefine
import Q484.CrystalFull.TransportPowerKillPure
namespace Q484.Crystal
set_option backward.isDefEq.respectTransparency true
universe u
set_option maxHeartbeats 7000000
variable {R : Type u} [CommRing R] {I : Ideal R} {g : DividedPowers I}
    {W A : WeierstrassCurve.Affine R} [W.IsElliptic] [A.IsElliptic] {q : ℕ}
theorem transportArrowDoubleSquare20 {p n : ℕ}
    (m' : R) (hm : I = Ideal.span {m'}) (hp : p.Prime) (hn : (p : R)^n = 0)
    (P : TraceFrobAction g (p^n) A W q) {A₀ W₀ : WeierstrassCurve.Affine R} [A₀.IsElliptic] [W₀.IsElliptic] (P₀ : TraceFrobAction g (p^n) A₀ W₀ q) (D₁ D₂ : Matrix (Fin 2) (Fin 2) R)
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
    {D E F : Type u} (b : PrimitiveCover R U V S X Y Z D E F)
    (v : D) (t : E) (hb : b.realized g (p^n))
    (mata : transportLiftMatrix (traceTransportBasis A).equiv ((traceTransportBasis A₀).equiv.trans (transportDoubleRefine R A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀) Y JA X Z aA bA cA dA habA hcdA))
      ((transportPureCover al ar ah au av).homologyMap PUnit.unit PUnit.unit) = D₁)
    (matw : transportLiftMatrix (traceTransportBasis W).equiv ((traceTransportBasis W₀).equiv.trans (transportDoubleRefine R W₀.CoordinateRing (pdInfinityRing W₀) (pdAffineIntersection W₀) V JW U S aW bW cW dW habW hcdW))
      (w.homologyMap iw jw) = D₂)
    (hl : let π := Ideal.Quotient.mk (I.map (algebraMap R X))
      π (b.left.f v (w.left.f iw (traceFrobX W))) = π ((al (traceFrobX A))^q) ∧
      π (b.left.f v (w.left.f iw (traceFrobY W))) = π ((al (traceFrobY A))^q))
    (hr : let π := Ideal.Quotient.mk (I.map (algebraMap R Y))
      π (b.right.f t (w.right.f jw (traceFrobT W))) = π ((ar (traceFrobT A))^q) ∧
      π (b.right.f t (w.right.f jw (traceFrobZ W))) = π ((ar (traceFrobZ A))^q))
    (h₀l : let π := Ideal.Quotient.mk (I.map (algebraMap R X))
      π (b.left.f v (algebraMap W₀.CoordinateRing U (traceFrobX W₀))) = π ((algebraMap A₀.CoordinateRing X (traceFrobX A₀))^q) ∧
      π (b.left.f v (algebraMap W₀.CoordinateRing U (traceFrobY W₀))) = π ((algebraMap A₀.CoordinateRing X (traceFrobY A₀))^q))
    (h₀r : let π := Ideal.Quotient.mk (I.map (algebraMap R Y))
      π (b.right.f t (algebraMap (pdInfinityRing W₀) V (traceFrobT W₀))) = π ((algebraMap (pdInfinityRing A₀) Y (traceFrobT A₀))^q) ∧
      π (b.right.f t (algebraMap (pdInfinityRing W₀) V (traceFrobZ W₀))) = π ((algebraMap (pdInfinityRing A₀) Y (traceFrobZ A₀))^q))
    : P.matrix * D₁ = D₂ * P₀.matrix := by
  have hz : ((p^n : ℕ) : R) = 0 := by rw [Nat.cast_pow,hn]
  have ha := transport_pure_realized_principal al ar ah au av g m' hm (pow_pos hp.pos n) hz
  have hw := realw
  have ra : (transportDoubleCover (R:=R) (B:=A₀.CoordinateRing) (C:=pdInfinityRing A₀)
      (T:=pdAffineIntersection A₀) (S:=JA) (U:=X) (V:=Y) (H:=Z)).realized g (p^n) := by
    unfold transportDoubleCover
    exact transport_pure_realized_principal _ _ _ _ _ g m' hm (pow_pos hp.pos n) hz
  have rw₀ : (transportDoubleCover (R:=R) (B:=W₀.CoordinateRing) (C:=pdInfinityRing W₀)
      (T:=pdAffineIntersection W₀) (S:=JW) (U:=U) (V:=V) (H:=S)).realized g (p^n) := by
    unfold transportDoubleCover
    exact transport_pure_realized_principal _ _ _ _ _ g m' hm (pow_pos hp.pos n) hz
  obtain ⟨ha₀,ma⟩ := transport_double_pure (S:=JA) aA bA cA dA habA hcdA _ ra (traceTransportBasis A₀).equiv
  obtain ⟨hw₀,mw⟩ := transport_double_pure (S:=JW) aW bW cW dW habW hcdW _ rw₀ (traceTransportBasis W₀).equiv
  apply TransportArrowDiagram.square
  refine TransportArrowDiagram.ofCoordinates20 m' hm hp hn P P₀ D₁ D₂
    (transportPureCover al ar ah au av) w b
    PUnit.unit PUnit.unit iw jw v t ha hw hb
    ((traceTransportBasis W₀).equiv.trans (transportDoubleRefine R W₀.CoordinateRing (pdInfinityRing W₀) (pdAffineIntersection W₀) V JW U S aW bW cW dW habW hcdW))
    ((traceTransportBasis A₀).equiv.trans (transportDoubleRefine R A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀) Y JA X Z aA bA cA dA habA hcdA))
    _ _ PUnit.unit PUnit.unit PUnit.unit PUnit.unit ha₀ hw₀ ma mw mata matw ?_ ?_
  · exact TransportPowerCoordinates.ofOverlap (transportPureCover al ar ah au av)
      PUnit.unit PUnit.unit PUnit.unit rfl rfl _ _ hl hr
  · exact TransportPowerCoordinates.ofOverlap
      (transportDoubleCover (R:=R) (B:=A₀.CoordinateRing) (C:=pdInfinityRing A₀) (T:=pdAffineIntersection A₀)
        (S:=JA) (U:=X) (V:=Y) (H:=Z))
      PUnit.unit PUnit.unit PUnit.unit rfl rfl _ _ h₀l h₀r
#print axioms transportArrowDoubleSquare20
end Q484.Crystal

