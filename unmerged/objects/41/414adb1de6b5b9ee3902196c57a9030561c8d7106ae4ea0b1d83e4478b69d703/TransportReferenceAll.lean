import Q484.CrystalFull.TransportReferenceActual
namespace Q484.Crystal
open Filter
universe u
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
theorem transport_reference_all {K : Type u} [NormedField K] [CompleteSpace K] [CharZero K] [IsUltrametricDist K]
    {O k : Type u} [CommRing O] [Field k] [Finite k] [Algebra O k] {p : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
    {r δ : ℕ} (hq : 1 < p^r) (card : Nat.card k = p^δ) (dvd : δ ∣ r)
    (β : O →+* traceTransportBall K)
    (sur₀ : Function.Surjective (algebraMap O k))
    (ker₀ : RingHom.ker (algebraMap O k) = Ideal.span {(p:O)})
    (Y₀ : WeierstrassCurve.Affine O) [Y₀.IsElliptic]
    (b : pdInfinityRing Y₀) (e d : Y₀.CoordinateRing) (n₀ : ℕ)
    (ov : ReferenceOpen (Y₀.map (algebraMap O k)) ((traceCurveExtension Y₀ k).infinity b)
      ((traceCurveExtension Y₀ k).affine e) ((traceCurveExtension Y₀ k).affine d) n₀)
   {V₁ JW₁ U₁ S₁ : Type u} [CommRing V₁] [CommRing JW₁]
  [CommRing U₁] [CommRing S₁]
  [Algebra k V₁] [Algebra k JW₁]
  [Algebra k U₁] [Algebra k S₁]
  [Algebra (Y₀.map (algebraMap O k)).CoordinateRing JW₁] [Algebra (pdInfinityRing (Y₀.map (algebraMap O k))) JW₁] [Algebra V₁ JW₁] [Algebra (pdAffineIntersection (Y₀.map (algebraMap O k))) JW₁] [Algebra (pdInfinityRing (Y₀.map (algebraMap O k))) V₁]
  [IsScalarTower k (Y₀.map (algebraMap O k)).CoordinateRing JW₁] [IsScalarTower k (pdInfinityRing (Y₀.map (algebraMap O k))) JW₁] [IsScalarTower k V₁ JW₁]
  [IsScalarTower k (pdAffineIntersection (Y₀.map (algebraMap O k))) JW₁] [IsScalarTower k (pdInfinityRing (Y₀.map (algebraMap O k))) V₁]
  [IsScalarTower (Y₀.map (algebraMap O k)).CoordinateRing (pdAffineIntersection (Y₀.map (algebraMap O k))) JW₁] [IsScalarTower (pdInfinityRing (Y₀.map (algebraMap O k))) (pdAffineIntersection (Y₀.map (algebraMap O k))) JW₁] [IsScalarTower (pdInfinityRing (Y₀.map (algebraMap O k))) V₁ JW₁]
  [Algebra V₁ S₁] [Algebra (Y₀.map (algebraMap O k)).CoordinateRing S₁] [Algebra U₁ S₁] [Algebra JW₁ S₁] [Algebra (Y₀.map (algebraMap O k)).CoordinateRing U₁]
  [IsScalarTower k V₁ S₁] [IsScalarTower k (Y₀.map (algebraMap O k)).CoordinateRing S₁] [IsScalarTower k U₁ S₁]
  [IsScalarTower k JW₁ S₁] [IsScalarTower k (Y₀.map (algebraMap O k)).CoordinateRing U₁]
  [IsScalarTower V₁ JW₁ S₁] [IsScalarTower (Y₀.map (algebraMap O k)).CoordinateRing JW₁ S₁] [IsScalarTower (Y₀.map (algebraMap O k)).CoordinateRing U₁ S₁]


    [IsLocalization.Away ((traceCurveExtension Y₀ k).affine d) U₁]
    [IsLocalization.Away ((traceCurveExtension Y₀ k).infinity b) V₁]
    [IsLocalization.Away ((traceFrobY (Y₀.map (algebraMap O k)) * (traceCurveExtension Y₀ k).affine e)*
      (traceCurveExtension Y₀ k).affine d) S₁]
    (wl : (Y₀.map (algebraMap O k)).CoordinateRing →ₐ[k] U₁) (wr : pdInfinityRing (Y₀.map (algebraMap O k)) →ₐ[k] V₁)
    (wh : pdAffineIntersection (Y₀.map (algebraMap O k)) →ₐ[k] S₁)
    (wu : ∀ x, wh (algebraMap (Y₀.map (algebraMap O k)).CoordinateRing (pdAffineIntersection (Y₀.map (algebraMap O k))) x) = algebraMap U₁ S₁ (wl x))
    (wv : ∀ x, wh (traceTransportOverlapMap (Y₀.map (algebraMap O k)) x) = algebraMap V₁ S₁ (wr x)) 
    (W : WeierstrassCurve.Affine (traceTransportBall K)) [W.IsElliptic] (hw : W = Y₀.map β) :
    let E := Y₀.map (algebraMap O k)
    ∃ Z : ∀ n : ℕ,
      let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
      {T : Matrix (Fin 2) (Fin 2) (traceTransportBall K ⧸ J) //
        TransportReferenceValue (traceTransportPadicPD p _) p (n+1)
          (W.map (Ideal.Quotient.mk J)) T},
    ∀ {RA₀ : Type u} [CommRing RA₀] [Algebra RA₀ k]
      (α : RA₀ →+* traceTransportBall K)
    (hρ : ∀ x y, algebraMap RA₀ k x = algebraMap O k y → ‖(α x : K) - (β y : K)‖ < 1)
    (A₀ : WeierstrassCurve.Affine RA₀) [A₀.IsElliptic]
    (eq₁ : A₀.map (algebraMap RA₀ k) = E)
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
    (hb : HEq ((traceCurveExtension A₀ k).infinity bA₀) ((traceCurveExtension Y₀ k).infinity b))
    (he : HEq ((traceCurveExtension A₀ k).affine e₀) ((traceCurveExtension Y₀ k).affine e))
    (ht : HEq ((traceCurveExtension A₀ k).affine dA₀) ((traceCurveExtension Y₀ k).affine d))
    (l : UA₀ →+* U₁) (v : VA₀ →+* V₁)
    (hl : ∀ z, l (algebraMap A₀.CoordinateRing UA₀ z) =
      algebraMap E.CoordinateRing U₁ (eq₁ ▸ (traceCurveExtension A₀ k).affine z))
    (hv : ∀ z, v (algebraMap (pdInfinityRing A₀) VA₀ z) =
      algebraMap (pdInfinityRing E) V₁ (eq₁ ▸ (traceCurveExtension A₀ k).infinity z))
    (htt : ∀ i, l (fA₀ (![traceFrobX A₀,traceFrobY A₀] i)) = wl (![traceFrobX E,traceFrobY E] i))
    (hu : ∀ i, v (gA₀ (![traceFrobT A₀,traceFrobZ A₀] i)) = wr (![traceFrobT E,traceFrobZ E] i)),
    let D := transportLiftMatrix (traceTransportBasis A₀).equiv (traceTransportBasis A₀).equiv
      (transportDoublePull RA₀ A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀) VA₀ SA₀ UA₀ HA₀ aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀)
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
      let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
      let π := Ideal.Quotient.mk J
      letI : Algebra RA₀ (traceTransportBall K ⧸ J) := (π.comp α).toAlgebra
      TransportDoubleSource (traceTransportPadicPD p _) (n+1)
        (A₀.map (algebraMap RA₀ (traceTransportBall K ⧸ J))) (W.map π) p (r*m)
        (D.map (algebraMap RA₀ (traceTransportBall K ⧸ J))) (Z n).val := by
  subst W
  intro E
  obtain ⟨Z,hz⟩ := transport_reference_series (JW₁:=JW₁) β sur₀ ker₀ Y₀ b e d n₀ ov wl wr wh wu wv
  refine ⟨Z,?_⟩
  intro RA₀ _ _ α hρ A₀ _ eq₁ sur VA₀ SA₀ UA₀ HA₀
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ aA₀ bA₀ cA₀ dA₀ _ _ _ _ _ _ _ _ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀ e₀ he₀ hZ hm hov hb he ht l v hl hv htt hu
  exact transport_reference_actual (SA₀:=SA₀) (Fact.out : p.Prime) hq α β hρ ker₀ card dvd A₀ Y₀ E eq₁ rfl sur
    aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀ e₀ he₀ hZ hm hov
    b e d hb he ht wl.toRingHom wr.toRingHom sur₀ _ _ ht hb l v hl hv htt hu _ rfl Z hz
#print axioms transport_reference_all
end Q484.Crystal
