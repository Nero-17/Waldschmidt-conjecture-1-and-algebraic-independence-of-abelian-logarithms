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
theorem TransportLiftDiagram.ofDoubleOpens {p n r : ℕ} [Fact p.Prime] (hpi : (p:R) ∈ I)
    (m' : R) (hm : I = Ideal.span {m'}) (hp : p.Prime) (hn : (p : R)^n = 0)
    (P : TraceFrobAction g (p^n) A W (p^r)) (D₁ D₂ : Matrix (Fin 2) (Fin 2) R)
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
    (f : U →ₐ[R] X) (k : V →ₐ[R] Y)
    (ud : IsUnit (algebraMap X Z (f (algebraMap W.CoordinateRing U cW))))
    (ue : IsUnit (algebraMap Y Z (k (algebraMap (pdInfinityRing W) V aW))))

    (uj : IsUnit ((IsLocalization.Away.liftAlgHom (algebraMap (pdInfinityRing W) V aW)
      (f := (IsScalarTower.toAlgHom R Y Z).comp k) ue : JW →ₐ[R] Z)
      (algebraMap W.CoordinateRing JW dW)))
    (mata : transportLiftMatrix (traceTransportBasis A).equiv ((traceTransportBasis A).equiv.trans (transportDoubleRefine R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) Y JA X Z aA bA cA dA habA hcdA))
      ((transportPureCover al ar ah au av).homologyMap PUnit.unit PUnit.unit) = D₁)
    (matw : transportLiftMatrix (traceTransportBasis W).equiv ((traceTransportBasis W).equiv.trans (transportDoubleRefine R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) V JW U S aW bW cW dW habW hcdW))
      ((transportPureCover wl wr wh wu wv).homologyMap PUnit.unit PUnit.unit) = D₂)
    (left : TransportChartFractions I (p^r)
      ![algebraMap A.CoordinateRing X (traceFrobX A),algebraMap A.CoordinateRing X (traceFrobY A)] ![al (traceFrobX A),al (traceFrobY A)]
      ![algebraMap W.CoordinateRing U (traceFrobX W),algebraMap W.CoordinateRing U (traceFrobY W)] ![wl (traceFrobX W),wl (traceFrobY W)])
    (right : TransportChartFractions I (p^r)
      ![algebraMap (pdInfinityRing A) Y (traceFrobT A),algebraMap (pdInfinityRing A) Y (traceFrobZ A)] ![ar (traceFrobT A),ar (traceFrobZ A)]
      ![algebraMap (pdInfinityRing W) V (traceFrobT W),algebraMap (pdInfinityRing W) V (traceFrobZ W)] ![wr (traceFrobT W),wr (traceFrobZ W)])
    (h₀l : let π := Ideal.Quotient.mk (I.map (algebraMap R X))
      π (f (algebraMap W.CoordinateRing U (traceFrobX W))) = π ((algebraMap A.CoordinateRing X (traceFrobX A))^(p^r)) ∧
      π (f (algebraMap W.CoordinateRing U (traceFrobY W))) = π ((algebraMap A.CoordinateRing X (traceFrobY A))^(p^r)))
    (h₀r : let π := Ideal.Quotient.mk (I.map (algebraMap R Y))
      π (k (algebraMap (pdInfinityRing W) V (traceFrobT W))) = π ((algebraMap (pdInfinityRing A) Y (traceFrobT A))^(p^r)) ∧
      π (k (algebraMap (pdInfinityRing W) V (traceFrobZ W))) = π ((algebraMap (pdInfinityRing A) Y (traceFrobZ A))^(p^r)))
    : TransportLiftDiagram P D₁ D₂ := by

  let d := algebraMap W.CoordinateRing U cW
  let e := algebraMap (pdInfinityRing W) V aW
  let j := algebraMap W.CoordinateRing JW dW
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
  have aa := base A (C:=X) (D:=Y) (H:=JA) (T:=Z)
  have ww := base W (C:=U) (D:=V) (H:=JW) (T:=S)
  have hh := transport_power_chart_residue (A:=A) (W:=W) f k aa.1 aa.2 h₀l h₀r
  let π := Ideal.Quotient.mk (I.map (algebraMap R Z))
  have h₁ := congrArg (fun x => π (l' x)) ww.1
  have h₂ := congrArg (fun x => π (l' x)) ww.2
  simp only [map_mul,map_one,hr] at h₁ h₂
  obtain ⟨ex,ey⟩ := transport_power_overlap_eq hh.1 hh.2 h₁ h₂
  refine TransportLiftDiagram.ofDoubleFractions (JA:=JA) (JW:=JW) hpi m' hm hp hn P D₁ D₂
    aA bA cA dA habA hcdA aW bW cW dW habW hcdW al ar ah au av wl wr wh wu wv f k l l' hl hr
    ?_ ?_ mata matw left right h₀l h₀r
  · apply Ideal.Quotient.eq.mp
    rw [IsScalarTower.algebraMap_apply W.CoordinateRing U S,hl]
    exact ex
  · apply Ideal.Quotient.eq.mp
    rw [IsScalarTower.algebraMap_apply W.CoordinateRing U S,hl]
    exact ey
#print axioms TransportLiftDiagram.ofDoubleOpens
end Q484.Crystal
