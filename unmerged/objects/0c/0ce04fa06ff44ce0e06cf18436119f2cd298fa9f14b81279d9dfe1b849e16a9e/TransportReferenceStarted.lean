import Q484.CrystalFull.TransportReferenceSeed
namespace Q484.Crystal
open Filter
universe u
set_option maxHeartbeats 520000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
theorem transport_reference_started {K : Type u} [NormedField K] [CompleteSpace K] [CharZero K] [IsUltrametricDist K]
    {O k : Type u} [CommRing O] [Field k] [Finite k] [Algebra O k] {p : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
    {r δ : ℕ} (hq : 1 < p^r) (card : Nat.card k = p^δ) (dvd : δ ∣ r)
    (β : O →+* traceTransportBall K)
    (sur₀ : Function.Surjective (algebraMap O k))
    (ker₀ : RingHom.ker (algebraMap O k) = Ideal.span {(p:O)})
    (Y₀ : WeierstrassCurve.Affine O) [Y₀.IsElliptic]
    (E : WeierstrassCurve.Affine k) (eq : Y₀.map (algebraMap O k) = E)
    (b : pdInfinityRing E) (e d : E.CoordinateRing) 
   {V₁ JW₁ U₁ S₁ : Type u} [CommRing V₁] [CommRing JW₁]
  [CommRing U₁] [CommRing S₁]
  [Algebra k V₁] [Algebra k JW₁]
  [Algebra k U₁] [Algebra k S₁]
  [Algebra E.CoordinateRing JW₁] [Algebra (pdInfinityRing E) JW₁] [Algebra V₁ JW₁] [Algebra (pdAffineIntersection E) JW₁] [Algebra (pdInfinityRing E) V₁]
  [IsScalarTower k E.CoordinateRing JW₁] [IsScalarTower k (pdInfinityRing E) JW₁] [IsScalarTower k V₁ JW₁]
  [IsScalarTower k (pdAffineIntersection E) JW₁] [IsScalarTower k (pdInfinityRing E) V₁]
  [IsScalarTower E.CoordinateRing (pdAffineIntersection E) JW₁] [IsScalarTower (pdInfinityRing E) (pdAffineIntersection E) JW₁] [IsScalarTower (pdInfinityRing E) V₁ JW₁]
  [Algebra V₁ S₁] [Algebra E.CoordinateRing S₁] [Algebra U₁ S₁] [Algebra JW₁ S₁] [Algebra E.CoordinateRing U₁]
  [IsScalarTower k V₁ S₁] [IsScalarTower k E.CoordinateRing S₁] [IsScalarTower k U₁ S₁]
  [IsScalarTower k JW₁ S₁] [IsScalarTower k E.CoordinateRing U₁]
  [IsScalarTower V₁ JW₁ S₁] [IsScalarTower E.CoordinateRing JW₁ S₁] [IsScalarTower E.CoordinateRing U₁ S₁]


    [IsLocalization.Away d U₁]
    [IsLocalization.Away b V₁]
    [IsLocalization.Away ((traceFrobY E * e)*
      d) S₁]
    {RA₀ : Type u} [CommRing RA₀] [Algebra RA₀ k]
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
    (hb : HEq ((traceCurveExtension A₀ k).infinity bA₀) b)
    (he : HEq ((traceCurveExtension A₀ k).affine e₀) e)
    (ht : HEq ((traceCurveExtension A₀ k).affine dA₀) d)
    (W : WeierstrassCurve.Affine (traceTransportBall K)) [W.IsElliptic] (hw : W = Y₀.map β) :
    ∃ (wl : E.CoordinateRing →ₐ[k] U₁) (wr : pdInfinityRing E →ₐ[k] V₁)
    (l : UA₀ →+* U₁) (v : VA₀ →+* V₁)
    ,
     (∀ z, l (algebraMap A₀.CoordinateRing UA₀ z) =
      algebraMap E.CoordinateRing U₁ (eq₁ ▸ (traceCurveExtension A₀ k).affine z)) ∧
     (∀ z, v (algebraMap (pdInfinityRing A₀) VA₀ z) =
      algebraMap (pdInfinityRing E) V₁ (eq₁ ▸ (traceCurveExtension A₀ k).infinity z)) ∧
     (∀ i, l (fA₀ (![traceFrobX A₀,traceFrobY A₀] i)) = wl (![traceFrobX E,traceFrobY E] i)) ∧
     (∀ i, v (gA₀ (![traceFrobT A₀,traceFrobZ A₀] i)) = wr (![traceFrobT E,traceFrobZ E] i)) ∧
    ∃ Z : ∀ n : ℕ,
      let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
      {T : Matrix (Fin 2) (Fin 2) (traceTransportBall K ⧸ J) //
        TransportReferenceValue (traceTransportPadicPD p _) p (n+1)
          (W.map (Ideal.Quotient.mk J)) T},
    (let D := transportLiftMatrix (traceTransportBasis A₀).equiv (traceTransportBasis A₀).equiv
      (transportDoublePull RA₀ A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀) VA₀ SA₀ UA₀ HA₀ aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀)
     ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
      let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
      let π := Ideal.Quotient.mk J
      letI : Algebra RA₀ (traceTransportBall K ⧸ J) := (π.comp α).toAlgebra
      TransportDoubleSource (traceTransportPadicPD p _) (n+1)
        (A₀.map (algebraMap RA₀ (traceTransportBall K ⧸ J))) (W.map π) p (r*m)
        (D.map (algebraMap RA₀ (traceTransportBall K ⧸ J))) (Z n).val) ∧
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
    (hb : HEq ((traceCurveExtension A₀ k).infinity bA₀) b)
    (he : HEq ((traceCurveExtension A₀ k).affine e₀) e)
    (ht : HEq ((traceCurveExtension A₀ k).affine dA₀) d)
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
  have ov : ReferenceOpen E b e d hm := by
    refine ReferenceOpen.change eq₁ hb he ht ?_
    obtain ⟨h₁,h₂,h₃,_⟩ := transport_open_scalar A₀ (traceCurveExtension A₀ k) bA₀ e₀ dA₀ hm
      (hZ ▸ habA₀) (he₀ ▸ hcdA₀) hov
    exact ⟨h₁,h₂,h₃⟩
  have hc : HEq ((traceCurveExtension A₀ k).affine cA₀) (traceFrobY E * e) := by
    cases eq₁
    rw [he₀,map_mul,(traceCurveExtension A₀ k).y,eq_of_heq he]
  obtain ⟨wl,wr,l,v,hl,hv,htt,hu,Z,h⟩ := transport_reference_seed (U₁:=U₁) (V₁:=V₁) (S₁:=S₁) (JW₁:=JW₁) (SA₀:=SA₀) hq card dvd
    β sur₀ ker₀ Y₀ E eq b e d hm ov α hρ A₀ eq₁ sur aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀
    fA₀ gA₀ hA₀ hfA₀ hgA₀ e₀ he₀ hZ hm hov hb he ht hc W hw
  refine ⟨wl,wr,l,v,hl,hv,htt,hu,Z,?_,h⟩
  exact h (UA₀:=UA₀) (VA₀:=VA₀) (HA₀:=HA₀) (SA₀:=SA₀) α hρ A₀ eq₁ sur aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀
    fA₀ gA₀ hA₀ hfA₀ hgA₀ e₀ he₀ hZ hm hov hb he ht l v hl hv htt hu
#print axioms transport_reference_started
end Q484.Crystal
