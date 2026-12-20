import Q484.CrystalFull.TransportReferenceApply
namespace Q484.Crystal
open Filter MvPolynomial
universe u
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
theorem transport_reference_actual
    {K : Type u} [NormedField K] [CompleteSpace K] [CharZero K] [IsUltrametricDist K]
    {p r d : ℕ} {RA₀ O k : Type u} [CommRing RA₀] [CommRing O] [Field k] [Finite k]
    [Fact p.Prime] [Algebra ℤ_[p] (traceTransportBall K)]
    [Algebra RA₀ k] [Algebra O k] (hp : p.Prime) (hq : 1 < p^r)
    (α : RA₀ →+* traceTransportBall K) (β : O →+* traceTransportBall K)
    (hρ : ∀ x y, algebraMap RA₀ k x = algebraMap O k y → ‖(α x : K) - (β y : K)‖ < 1)
    (ker : RingHom.ker (algebraMap O k) = Ideal.span {(p:O)})
    (card : Nat.card k = p^d) (dvd : d ∣ r)
    (A₀ : WeierstrassCurve.Affine RA₀) [A₀.IsElliptic]
    (Y₀ : WeierstrassCurve.Affine O) [Y₀.IsElliptic]
    (E : WeierstrassCurve.Affine k)
    (eq₁ : A₀.map (algebraMap RA₀ k) = E) (eq₂ : Y₀.map (algebraMap O k) = E)
    (sur : Function.Surjective (algebraMap RA₀ k))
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
    (b' : pdInfinityRing Y₀) (e' t' : Y₀.CoordinateRing)
    (hb : HEq ((traceCurveExtension A₀ k).infinity bA₀) ((traceCurveExtension Y₀ k).infinity b'))
    (he : HEq ((traceCurveExtension A₀ k).affine e₀) ((traceCurveExtension Y₀ k).affine e'))
    (ht : HEq ((traceCurveExtension A₀ k).affine dA₀) ((traceCurveExtension Y₀ k).affine t'))
    {U₁ V₁ : Type u} [CommRing U₁] [CommRing V₁]
    [Algebra E.CoordinateRing U₁] [Algebra (pdInfinityRing E) V₁]
    (wl : E.CoordinateRing →+* U₁) (wr : pdInfinityRing E →+* V₁)
    (surβ : Function.Surjective (algebraMap O k))
    (D₁ : E.CoordinateRing) (B₁ : pdInfinityRing E)
    [IsLocalization.Away D₁ U₁] [IsLocalization.Away B₁ V₁]
    (hd : (traceCurveExtension A₀ k).affine dA₀ ≍ D₁)
    (hbb : (traceCurveExtension A₀ k).infinity bA₀ ≍ B₁)
    (l : UA₀ →+* U₁) (v : VA₀ →+* V₁)
    (hl : ∀ z, l (algebraMap A₀.CoordinateRing UA₀ z) =
      algebraMap E.CoordinateRing U₁ (eq₁ ▸ (traceCurveExtension A₀ k).affine z))
    (hv : ∀ z, v (algebraMap (pdInfinityRing A₀) VA₀ z) =
      algebraMap (pdInfinityRing E) V₁ (eq₁ ▸ (traceCurveExtension A₀ k).infinity z))
    (htt : ∀ i, l (fA₀ (![traceFrobX A₀,traceFrobY A₀] i)) = wl (![traceFrobX E,traceFrobY E] i))
    (hu : ∀ i, v (gA₀ (![traceFrobT A₀,traceFrobZ A₀] i)) = wr (![traceFrobT E,traceFrobZ E] i))
    (W : WeierstrassCurve.Affine (traceTransportBall K)) [W.IsElliptic] (hw : W = Y₀.map β)
    (Z : ∀ n : ℕ,
      let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
      {T : Matrix (Fin 2) (Fin 2) (traceTransportBall K ⧸ J) //
        TransportReferenceValue (traceTransportPadicPD p _) p (n+1) (W.map (Ideal.Quotient.mk J)) T})
    (hz : ∀ n : ℕ,
      let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
      let R := traceTransportBall K ⧸ J
      let π := Ideal.Quotient.mk J
      letI : Algebra O R := (π.comp β).toAlgebra
      let g := traceTransportPadicPD p R
      ∀ Q : Matrix (Fin 2) (Fin 2) R → Prop,
      TransportReferenceTest β π Y₀ E b' e' t' wl wr g p (n+1) Q → Q (Z n).val) :
    let D := transportLiftMatrix (traceTransportBasis A₀).equiv (traceTransportBasis A₀).equiv
      (transportDoublePull RA₀ A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀) VA₀ SA₀ UA₀ HA₀ aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀)
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
      let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
      let π := Ideal.Quotient.mk J
      letI : Algebra RA₀ (traceTransportBall K ⧸ J) := (π.comp α).toAlgebra
      TransportDoubleSource (traceTransportPadicPD p _) (n+1)
        (A₀.map (algebraMap RA₀ (traceTransportBall K ⧸ J))) (W.map π) p (r*m)
        (D.map (algebraMap RA₀ (traceTransportBall K ⧸ J))) (Z n).val := by
  intro D
  apply transport_reference_apply (r:=r) β α Y₀ E b' e' t' wl wr A₀ D W hw Z hz
  exact transport_reference_from_reduction (SA₀:=SA₀) hp hq α β hρ ker card dvd A₀ Y₀ E eq₁ eq₂ sur
    aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀ e₀ he₀ hZ hm hov
    b' e' t' hb he ht wl wr surβ D₁ B₁ hd hbb l v hl hv htt hu
#print axioms transport_reference_actual
end Q484.Crystal
