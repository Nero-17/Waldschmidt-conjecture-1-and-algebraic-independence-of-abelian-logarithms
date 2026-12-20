import Q484.CrystalFull.TransportArrowFractions20
import Q484.CrystalFull.TransportReferenceDoubleFractions
import Q484.CrystalFull.TransportPowerKillResidue
import Q484.CrystalFull.TransportDoubleFractions
import Q484.CrystalFull.TransportChartFractions
import Q484.CrystalFull.TransportPowerKillDouble
namespace Q484.Crystal
set_option backward.isDefEq.respectTransparency true
universe u
set_option maxHeartbeats 7000000
variable {R : Type u} [CommRing R] {I : Ideal R} {g : DividedPowers I}
    {W A : WeierstrassCurve.Affine R} [W.IsElliptic] [A.IsElliptic] 
theorem transportArrowOpen20 {p n r : ℕ} [Fact p.Prime] (hpi : (p:R) ∈ I)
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
    (f : U →ₐ[R] X) (k : V →ₐ[R] Y)
    (ud : IsUnit (algebraMap X Z (f (algebraMap W₀.CoordinateRing U cW))))
    (ue : IsUnit (algebraMap Y Z (k (algebraMap (pdInfinityRing W₀) V aW))))

    (uj : IsUnit ((IsLocalization.Away.liftAlgHom (algebraMap (pdInfinityRing W₀) V aW)
      (f := (IsScalarTower.toAlgHom R Y Z).comp k) ue : JW →ₐ[R] Z)
      (algebraMap W₀.CoordinateRing JW dW)))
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
    (h₀l : let π := Ideal.Quotient.mk (I.map (algebraMap R X))
      π (f (algebraMap W₀.CoordinateRing U (traceFrobX W₀))) = π ((algebraMap A₀.CoordinateRing X (traceFrobX A₀))^(p^r)) ∧
      π (f (algebraMap W₀.CoordinateRing U (traceFrobY W₀))) = π ((algebraMap A₀.CoordinateRing X (traceFrobY A₀))^(p^r)))
    (h₀r : let π := Ideal.Quotient.mk (I.map (algebraMap R Y))
      π (k (algebraMap (pdInfinityRing W₀) V (traceFrobT W₀))) = π ((algebraMap (pdInfinityRing A₀) Y (traceFrobT A₀))^(p^r)) ∧
      π (k (algebraMap (pdInfinityRing W₀) V (traceFrobZ W₀))) = π ((algebraMap (pdInfinityRing A₀) Y (traceFrobZ A₀))^(p^r)))
    : P.matrix * D₁ = D₂ * P₀.matrix := by

  let d := algebraMap W₀.CoordinateRing U cW
  let e := algebraMap (pdInfinityRing W₀) V aW
  let j := algebraMap W₀.CoordinateRing JW dW
  let l : S →ₐ[R] Z := IsLocalization.Away.liftAlgHom d (f := (IsScalarTower.toAlgHom R X Z).comp f) ud
  let v : JW →ₐ[R] Z := IsLocalization.Away.liftAlgHom e (f := (IsScalarTower.toAlgHom R Y Z).comp k) ue

  letI : IsLocalization.Away j S := IsLocalization.Away.commutes JW U S cW dW
  let l' : S →ₐ[R] Z := IsLocalization.Away.liftAlgHom j (f := v) uj
  have hl (x : U) : l (algebraMap U S x) = algebraMap X Z (f x) :=
    IsLocalization.Away.lift_eq d (S:=S) (g:=((IsScalarTower.toAlgHom R X Z).comp f).toRingHom) ud x
  have hv (x : V) : v (algebraMap V JW x) = algebraMap Y Z (k x) :=
    IsLocalization.Away.lift_eq e (S:=JW) (g:=((IsScalarTower.toAlgHom R Y Z).comp k).toRingHom) ue x
  have hj (x : JW) : l' (algebraMap JW S x) = v x :=
    IsLocalization.Away.lift_eq j (S:=S) (g:=v.toRingHom) uj x
  have hr (y : V) : l' (algebraMap V S y) = algebraMap Y Z (k y) := by
    rw [IsScalarTower.algebraMap_apply V JW S,hj,hv]
  have base (E : WeierstrassCurve.Affine R) [E.IsElliptic]
      {C D H T : Type u} [CommRing C] [CommRing D] [CommRing H] [CommRing T]
      [Algebra E.CoordinateRing C] [Algebra (pdInfinityRing E) D]
      [Algebra E.CoordinateRing H] [Algebra (pdInfinityRing E) H]
      [Algebra (pdAffineIntersection E) H] [Algebra D H]
      [Algebra C T] [Algebra D T] [Algebra H T] [Algebra E.CoordinateRing T]
      [IsScalarTower E.CoordinateRing (pdAffineIntersection E) H]
      [IsScalarTower (pdInfinityRing E) (pdAffineIntersection E) H]
      [IsScalarTower (pdInfinityRing E) D H] [IsScalarTower D H T]
      [IsScalarTower E.CoordinateRing C T] [IsScalarTower E.CoordinateRing H T] :
      algebraMap D T (algebraMap (pdInfinityRing E) D (traceFrobT E)) =
        algebraMap C T (algebraMap E.CoordinateRing C (traceFrobX E)) *
        algebraMap D T (algebraMap (pdInfinityRing E) D (traceFrobZ E)) ∧
      algebraMap C T (algebraMap E.CoordinateRing C (traceFrobY E)) *
        algebraMap D T (algebraMap (pdInfinityRing E) D (traceFrobZ E)) = 1 := by
    rw [← IsScalarTower.algebraMap_apply E.CoordinateRing C T,
      ← IsScalarTower.algebraMap_apply E.CoordinateRing C T]
    simp only [IsScalarTower.algebraMap_apply D H T,← IsScalarTower.algebraMap_apply (pdInfinityRing E) D H,
      IsScalarTower.algebraMap_apply E.CoordinateRing H T,
      IsScalarTower.algebraMap_apply E.CoordinateRing (pdAffineIntersection E) H,
      IsScalarTower.algebraMap_apply (pdInfinityRing E) (pdAffineIntersection E) H,
      ← map_mul]
    constructor
    · exact congrArg (algebraMap H T) (congrArg (algebraMap (pdAffineIntersection E) H) (trace_transport_overlap_coordinates E).1)
    · exact (congrArg (algebraMap H T) ((congrArg (algebraMap (pdAffineIntersection E) H) (trace_transport_overlap_coordinates E).2).trans (map_one _))).trans (map_one _)
  have aa := base A₀ (C:=X) (D:=Y) (H:=JA) (T:=Z)
  have ww := base W₀ (C:=U) (D:=V) (H:=JW) (T:=S)
  have hh := transport_power_chart_residue (A:=A₀) (W:=W₀) f k aa.1 aa.2 h₀l h₀r
  let π := Ideal.Quotient.mk (I.map (algebraMap R Z))
  have h₁ := congrArg (fun x => π (l' x)) ww.1
  have h₂ := congrArg (fun x => π (l' x)) ww.2
  simp only [map_mul,map_one,hr] at h₁ h₂
  obtain ⟨ex,ey⟩ := transport_power_overlap_eq hh.1 hh.2 h₁ h₂
  refine transportArrowFractions20 (JA:=JA) (JW:=JW) hpi m' hm hp hn P P₀ D₁ D₂
    aA bA cA dA habA hcdA aW bW cW dW habW hcdW al ar ah au av w iw jw realw f k l l' hl hr
    ?_ ?_ mata matw left right h₀l h₀r
  · apply Ideal.Quotient.eq.mp
    rw [IsScalarTower.algebraMap_apply W₀.CoordinateRing U S,hl]
    exact ex
  · apply Ideal.Quotient.eq.mp
    rw [IsScalarTower.algebraMap_apply W₀.CoordinateRing U S,hl]
    exact ey
#print axioms transportArrowOpen20
end Q484.Crystal

