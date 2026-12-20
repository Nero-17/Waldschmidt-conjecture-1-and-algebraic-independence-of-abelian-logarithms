import Q484.CrystalFull.TransportReferenceLocal
import Q484.CrystalFull.TransportReferencePlanes
import Q484.CrystalFull.TransportOpenEventual
namespace Q484.Crystal
open Filter MvPolynomial
universe u
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
theorem transport_reference_uniform
    {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K]
    {p r d : ℕ} {RA₀ O k : Type u} [CommRing RA₀] [CommRing O] [Field k] [Finite k]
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
    (win : ∀ᶠ m : ℕ in atTop,
      TransportReferenceChart p (r*m) α β (algebraMap O k) ![traceFrobX A₀,traceFrobY A₀] ![traceFrobX E,traceFrobY E]
        ![fA₀ (traceFrobX A₀),fA₀ (traceFrobY A₀)] ![wl (traceFrobX E),wl (traceFrobY E)] ∧
      TransportReferenceChart p (r*m) α β (algebraMap O k) ![traceFrobT A₀,traceFrobZ A₀] ![traceFrobT E,traceFrobZ E]
        ![gA₀ (traceFrobT A₀),gA₀ (traceFrobZ A₀)] ![wr (traceFrobT E),wr (traceFrobZ E)]) :
    ∀ᶠ m : ℕ in atTop, ∀ {R : Type u} [CommRing R] (π : traceTransportBall K →+* R),
    letI : Algebra RA₀ R := (π.comp α).toAlgebra
    letI : Algebra O R := (π.comp β).toAlgebra
    let W := Y₀.map (algebraMap O R)
    let I := Ideal.span {(p:R)}
    ∀ (g : DividedPowers I) (n : ℕ)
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
    (iw : Lw) (jw : Mw) (realw : w.realized g (p^n)) 
    (ha' : aW = traceFrobZ W)
    (hb' : bW = (traceCurveExtension Y₀ R).infinity b')
    (hc' : cW = (traceCurveExtension Y₀ R).affine (traceFrobY Y₀ * e'))
    (hd' : dW = (traceCurveExtension Y₀ R).affine t')
    (gu : U₁ →+* U ⧸ (I.map (algebraMap R U))) (gv : V₁ →+* V ⧸ (I.map (algebraMap R V))),
    (∀ z, gu (algebraMap E.CoordinateRing U₁ (algebraMap k E.CoordinateRing (algebraMap O k z))) =
      Ideal.Quotient.mk _ (algebraMap R U (π (β z)))) →
    (∀ i, gu (algebraMap E.CoordinateRing U₁ (![traceFrobX E,traceFrobY E] i)) =
      Ideal.Quotient.mk _ (algebraMap W.CoordinateRing U (![traceFrobX W,traceFrobY W] i))) →
    (∀ i, gu (wl (![traceFrobX E,traceFrobY E] i)) =
      Ideal.Quotient.mk _ (w.left.f iw (![traceFrobX W,traceFrobY W] i))) →
    (∀ z, gv (algebraMap (pdInfinityRing E) V₁ (algebraMap k (pdInfinityRing E) (algebraMap O k z))) =
      Ideal.Quotient.mk _ (algebraMap R V (π (β z)))) →
    (∀ i, gv (algebraMap (pdInfinityRing E) V₁ (![traceFrobT E,traceFrobZ E] i)) =
      Ideal.Quotient.mk _ (algebraMap (pdInfinityRing W) V (![traceFrobT W,traceFrobZ W] i))) →
    (∀ i, gv (wr (![traceFrobT E,traceFrobZ E] i)) =
      Ideal.Quotient.mk _ (w.right.f jw (![traceFrobT W,traceFrobZ W] i))) →
    TransportDoubleSource g n (A₀.map (algebraMap RA₀ R)) W p (r*m)
      ((transportLiftMatrix (traceTransportBasis A₀).equiv (traceTransportBasis A₀).equiv
        (transportDoublePull RA₀ A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀) VA₀ SA₀ UA₀ HA₀ aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀)).map (algebraMap RA₀ R))
      (transportLiftMatrix (traceTransportBasis W).equiv
        ((traceTransportBasis W).equiv.trans (transportDoubleRefine R W.CoordinateRing (pdInfinityRing W)
          (pdAffineIntersection W) V JW U S aW bW cW dW habW hcdW))
        (w.homologyMap iw jw)) := by
  filter_upwards [win,transport_open_eventual hp hq α β hρ ker card dvd A₀ Y₀ E eq₁ eq₂ sur
    bA₀ e₀ dA₀ b' e' t' hb he ht] with m hm₁ hm₂
  intro R _ π
  letI : Algebra RA₀ R := (π.comp α).toAlgebra
  letI : Algebra O R := (π.comp β).toAlgebra
  intro g n V JW U S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ aW bW cW dW _ _ _ _ _ _ _ _ habW hcdW
  intro Lw Mw Jw w iw jw realw ha' hb' hc' hd' gu gv cu xu yu cv xv yv
  obtain ⟨aP,aQ,bP,bQ,cP,cQ,dP,dQ,ha,haA,haW,hb₁,hbA,hbW,hc,hcA,hcW,hd,hdA,hdW⟩ := hm₂ π
  rw [← he₀] at hcA
  refine transport_reference_local (JW:=JW) (SA₀:=SA₀) g (Y₀.map (π.comp β)) aW bW cW dW habW hcdW w iw jw realw
    A₀ aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀ e₀ he₀ hZ hm hov
    aP aQ ha haA (haW.trans ha'.symm) bP bQ hb₁ hbA (hbW.trans hb'.symm)
    cP cQ hc hcA (hcW.trans hc'.symm) dP dQ hd hdA (hdW.trans hd'.symm) ?_ ?_
  · intro X _ _ _ _ f
    refine hm₁.1 π f _ _ gu cu ?_ ?_
    · intro i; fin_cases i
      · exact xu 0
      · exact xu 1
    · intro i; fin_cases i
      · exact yu 0
      · exact yu 1
  · intro Y _ _ _ _ f
    refine hm₁.2 π f _ _ gv cv ?_ ?_
    · intro i; fin_cases i
      · exact xv 0
      · exact xv 1
    · intro i; fin_cases i
      · exact yv 0
      · exact yv 1
#print axioms transport_reference_uniform
end Q484.Crystal
