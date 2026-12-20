import Q484.CrystalFull.TransportReferenceReadout
import Q484.CrystalFull.TransportLiftSquareOpenScalar
namespace Q484.Crystal
open MvPolynomial
universe u
set_option maxHeartbeats 6500000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency true
private theorem compositeScalarTower {O R T : Type u} [CommRing O] [CommRing R] [CommRing T]
    [Algebra O R] [Algebra R T] :
    letI := ((algebraMap R T).comp (algebraMap O R)).toAlgebra
    IsScalarTower O R T := by
  letI := ((algebraMap R T).comp (algebraMap O R)).toAlgebra
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem transport_reference_local
    {R : Type u} [CommRing R] {I : Ideal R} (g : DividedPowers I)
    {p n : ℕ}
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

    {Lw Mw Jw : Type u}
    (w : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) U V S Lw Mw Jw)
    (iw : Lw) (jw : Mw) (realw : w.realized g (p^n)) :
    ∀ {RA₀ : Type u} [CommRing RA₀] [Algebra RA₀ R]
    (A₀ : WeierstrassCurve.Affine RA₀) [A₀.IsElliptic] {r : ℕ}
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
    (e₀ : A₀.CoordinateRing) (he₀ : cA₀ = traceFrobY A₀ * e₀)
    (hZ : aA₀ = traceFrobZ A₀)
    (hm : ℕ) (hov : traceTransportOverlapMap A₀ bA₀ =
      algebraMap A₀.CoordinateRing (pdAffineIntersection A₀) e₀ ^ 3 *
        traceTransportOverlapMap A₀ (traceFrobZ A₀) ^ hm)
    (aP aQ : MvPolynomial (Fin 2) R)
    (ha : ∀ j, aQ.coeff j - (aP.coeff j)^(p^r) ∈ I)
    (haA : eval₂ (algebraMap R (pdInfinityRing (A₀.map (algebraMap RA₀ R)))) ![traceFrobT (A₀.map (algebraMap RA₀ R)),traceFrobZ (A₀.map (algebraMap RA₀ R))] aP = traceFrobZ (A₀.map (algebraMap RA₀ R)))
    (haW : eval₂ (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] aQ = aW)
    (bP bQ : MvPolynomial (Fin 2) R)
    (hb : ∀ j, bQ.coeff j - (bP.coeff j)^(p^r) ∈ I)
    (hbA : eval₂ (algebraMap R (pdInfinityRing (A₀.map (algebraMap RA₀ R)))) ![traceFrobT (A₀.map (algebraMap RA₀ R)),traceFrobZ (A₀.map (algebraMap RA₀ R))] bP = (traceCurveExtension A₀ R).infinity bA₀)
    (hbW : eval₂ (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] bQ = bW)
    (cP cQ : MvPolynomial (Fin 2) R)
    (hc : ∀ j, cQ.coeff j - (cP.coeff j)^(p^r) ∈ I)
    (hcA : eval₂ (algebraMap R (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R)))) ![traceFrobX (A₀.map (algebraMap RA₀ R)),traceFrobY (A₀.map (algebraMap RA₀ R))] cP = (traceCurveExtension A₀ R).affine cA₀)
    (hcW : eval₂ (algebraMap R W.CoordinateRing) ![traceFrobX W,traceFrobY W] cQ = cW)
    (dP dQ : MvPolynomial (Fin 2) R)
    (hd : ∀ j, dQ.coeff j - (dP.coeff j)^(p^r) ∈ I)
    (hdA : eval₂ (algebraMap R (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R)))) ![traceFrobX (A₀.map (algebraMap RA₀ R)),traceFrobY (A₀.map (algebraMap RA₀ R))] dP = (traceCurveExtension A₀ R).affine dA₀)
    (hdW : eval₂ (algebraMap R W.CoordinateRing) ![traceFrobX W,traceFrobY W] dQ = dW)
    (left : ∀ (X : Type u) [CommRing X] [Algebra R X] [Algebra RA₀ X] [IsScalarTower RA₀ R X], ∀ pA₀ : UA₀ →ₐ[RA₀] X, TransportChartFractions' I (p^r)
      (pA₀.toRingHom ∘ algebraMap A₀.CoordinateRing UA₀ ∘ ![traceFrobX A₀, traceFrobY A₀])
      (pA₀.toRingHom ∘ ![fA₀ (traceFrobX A₀), fA₀ (traceFrobY A₀)])
      ![algebraMap W.CoordinateRing U (traceFrobX W),algebraMap W.CoordinateRing U (traceFrobY W)] ![w.left.f iw (traceFrobX W),w.left.f iw (traceFrobY W)])
    (right : ∀ (Y : Type u) [CommRing Y] [Algebra R Y] [Algebra RA₀ Y] [IsScalarTower RA₀ R Y], ∀ qA₀ : VA₀ →ₐ[RA₀] Y, TransportChartFractions' I (p^r)
      (qA₀.toRingHom ∘ algebraMap (pdInfinityRing A₀) VA₀ ∘ ![traceFrobT A₀, traceFrobZ A₀])
      (qA₀.toRingHom ∘ ![gA₀ (traceFrobT A₀), gA₀ (traceFrobZ A₀)])
      ![algebraMap (pdInfinityRing W) V (traceFrobT W),algebraMap (pdInfinityRing W) V (traceFrobZ W)] ![w.right.f jw (traceFrobT W),w.right.f jw (traceFrobZ W)]),
    TransportDoubleSource g n (A₀.map (algebraMap RA₀ R)) W p r
      ((transportLiftMatrix (traceTransportBasis A₀).equiv (traceTransportBasis A₀).equiv
        (transportDoublePull RA₀ A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀) VA₀ SA₀ UA₀ HA₀ aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀)).map (algebraMap RA₀ R))
      (transportLiftMatrix (traceTransportBasis W).equiv
        ((traceTransportBasis W).equiv.trans (transportDoubleRefine R W.CoordinateRing (pdInfinityRing W)
          (pdAffineIntersection W) V JW U S aW bW cW dW habW hcdW))
        (w.homologyMap iw jw)) := by
  intro RA₀ _ _ A₀ _ r
  intro VA₀ SA₀ UA₀ HA₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ aA₀ bA₀ cA₀ dA₀ _ _ _ _ _ _ _ _ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀
  intro e₀ he₀ hZ hm hov
  intro aP aQ ha haA haW bP bQ hb hbA hbW cP cQ hc hcA hcW dP dQ hd hdA hdW left right
  subst aA₀ cA₀
  let A := A₀.map (algebraMap RA₀ R)
  let u := traceCurveExtension A₀ R
  let b := u.infinity bA₀
  let e := u.affine e₀
  let d := u.affine dA₀
  let c := traceFrobY A * e
  obtain ⟨hab,hcd,_,hloc⟩ := transport_open_scalar A₀ u bA₀ e₀ dA₀ hm habA₀ hcdA₀ hov
  letI := traceTransportOverlapAlgebra A
  letI := trace_transport_overlap_tower A
  letI := trace_transport_overlap_localization A
  let Y := Localization.Away b
  let X := Localization.Away d
  let JA := Localization.Away (traceTransportOverlapMap A b)
  let Z := Localization.Away (algebraMap A.CoordinateRing JA d)
  obtain ⟨i,j,i₁,i₂,i₃,i₄,j₁,j₂,j₃,j₄⟩ := transport_double_rings A b e d hloc
  letI : Algebra RA₀ X := ((algebraMap R X).comp (algebraMap RA₀ R)).toAlgebra
  letI : Algebra RA₀ Y := ((algebraMap R Y).comp (algebraMap RA₀ R)).toAlgebra
  letI : Algebra RA₀ Z := ((algebraMap R Z).comp (algebraMap RA₀ R)).toAlgebra
  letI : SMul R X := (inferInstance : Algebra R X).toSMul
  letI : SMul RA₀ X := (inferInstance : Algebra RA₀ X).toSMul
  letI : SMul R Y := (inferInstance : Algebra R Y).toSMul
  letI : SMul RA₀ Y := (inferInstance : Algebra RA₀ Y).toSMul
  letI : SMul R Z := (inferInstance : Algebra R Z).toSMul
  letI : SMul RA₀ Z := (inferInstance : Algebra RA₀ Z).toSMul
  letI : IsScalarTower RA₀ R X := compositeScalarTower (O:=RA₀) (R:=R) (T:=X)
  letI : IsScalarTower RA₀ R Y := compositeScalarTower (O:=RA₀) (R:=R) (T:=Y)
  letI : IsScalarTower RA₀ R Z := compositeScalarTower (O:=RA₀) (R:=R) (T:=Z)
  have heq : u.affine (traceFrobY A₀ * e₀) = c := by rw [map_mul,u.y]; rfl
  change _ = u.affine (traceFrobY A₀ * e₀) at hcA
  rw [heq] at hcA
  exact transport_reference_readout (Y:=Y) (X:=X) (JA:=JA) (Z:=Z) (JW:=JW) (SA₀:=SA₀)
    g W aW bW cW dW habW hcdW w iw jw realw A₀ (traceFrobZ A) b c d hab hcd
    (traceFrobZ A₀) bA₀ (traceFrobY A₀ * e₀) dA₀ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀
    rfl heq rfl aP aQ ha haA haW bP bQ hb hbA hbW cP cQ hc hcA hcW dP dQ hd hdA hdW
    (left X) (right Y)
#print axioms transport_reference_local
end Q484.Crystal
