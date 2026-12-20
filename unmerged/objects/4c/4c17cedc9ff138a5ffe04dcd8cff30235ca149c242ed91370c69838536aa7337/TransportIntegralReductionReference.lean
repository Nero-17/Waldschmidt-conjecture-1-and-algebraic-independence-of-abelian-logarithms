import Q484.CrystalFull.TransportIntegralReduction
namespace Q484.Crystal
open Filter MvPolynomial
universe u
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
theorem transport_integral_reduction_reference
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
    (surβ : Function.Surjective (algebraMap O k))
    (D₁ : E.CoordinateRing) (B₁ : pdInfinityRing E)
    [IsLocalization.Away D₁ U₁] [IsLocalization.Away B₁ V₁]
    (hd : (traceCurveExtension A₀ k).affine dA₀ ≍ D₁)
    (hbb : (traceCurveExtension A₀ k).infinity bA₀ ≍ B₁)
    {geo : Type u} [Field geo] [DecidableEq geo] [Infinite geo] [IsAlgClosed geo] (Egeo : WeierstrassCurve geo) [Egeo.IsElliptic]
    [DecidableEq Egeo.toAffine.FunctionField] (A : TraceAtlas Egeo.toAffine)
    (ψ : AddMonoid.End Egeo.toAffine.Point)
    (pull : Egeo.toAffine.FunctionField →ₐ[geo] Egeo.toAffine.FunctionField)
    (hpull : tracePullEval A ψ pull)
    (ρ : RA₀ →+* geo) (Vgeo : WeierstrassCurve.Affine geo) (ι : pdAffineIntersection Vgeo →ₐ[geo] Egeo.toAffine.FunctionField)
    (shift : geo)
    (fx : ι (algebraMap Vgeo.CoordinateRing (pdAffineIntersection Vgeo) (traceFrobX Vgeo)) = traceGenericX Egeo.toAffine)
    (fy : ι (algebraMap Vgeo.CoordinateRing (pdAffineIntersection Vgeo) (traceFrobY Vgeo)) =
      traceGenericY Egeo.toAffine - algebraMap geo Egeo.toAffine.FunctionField shift)
    {X Y : Type u} [CommRing X] [CommRing Y] [Algebra geo X] [Algebra geo Y]
    [Algebra Vgeo.CoordinateRing X] [Algebra (pdInfinityRing Vgeo) Y]
    (l' : Vgeo.CoordinateRing →ₐ[geo] X) (r' : pdInfinityRing Vgeo →ₐ[geo] Y)
    (F : X →ₐ[geo] Egeo.toAffine.FunctionField) (G : Y →ₐ[geo] Egeo.toAffine.FunctionField)
    (hFinj : Function.Injective F) (hGinj : Function.Injective G)
    (ef : ∀ x, F (algebraMap Vgeo.CoordinateRing X x) = ι (algebraMap Vgeo.CoordinateRing (pdAffineIntersection Vgeo) x))
    (eg : ∀ x, G (algebraMap (pdInfinityRing Vgeo) Y x) = ι (algebraMap (pdInfinityRing Vgeo) (pdAffineIntersection Vgeo) x))
    (fl : ∀ x, F (l' x) = pull (ι (algebraMap Vgeo.CoordinateRing (pdAffineIntersection Vgeo) x)))
    (gr : ∀ x, G (r' x) = pull (ι (algebraMap (pdInfinityRing Vgeo) (pdAffineIntersection Vgeo) x)))
    
    (t : RA₀) (hshift : ρ t = shift)
    (act : TraceChartAction ρ
      (fun b => if b then pdLocY A₀ UA₀ + algebraMap RA₀ UA₀ t else pdLocX A₀ UA₀)
      (fun b => if b then fA₀ (traceFrobY A₀) + algebraMap RA₀ UA₀ t else fA₀ (traceFrobX A₀))
      Egeo Egeo ψ)
    (iGeo : U₁ →+* X) (jGeo : Vgeo₁ →+* Y) (hi : Function.Injective iGeo) (hj : Function.Injective jGeo)
    (σ : k →+* geo) (tower : σ.comp (algebraMap RA₀ k) = ρ)
    (basei : ∀ P : MvPolynomial (Fin 2) k,
      iGeo (algebraMap E.CoordinateRing U₁ (eval₂Hom (algebraMap k E.CoordinateRing) ![traceFrobX E,traceFrobY E] P)) =
      algebraMap Vgeo.CoordinateRing X (eval₂Hom (algebraMap geo Vgeo.CoordinateRing) ![traceFrobX Vgeo,traceFrobY Vgeo] (MvPolynomial.map σ P)))
    (vali : ∀ a, iGeo (wl (![traceFrobX E,traceFrobY E] a)) = l' (![traceFrobX Vgeo,traceFrobY Vgeo] a))
    (basej : ∀ P : MvPolynomial (Fin 2) k,
      jGeo (algebraMap (pdInfinityRing E) Vgeo₁ (eval₂Hom (algebraMap k (pdInfinityRing E)) ![traceFrobT E,traceFrobZ E] P)) =
      algebraMap (pdInfinityRing Vgeo) Y (eval₂Hom (algebraMap geo (pdInfinityRing Vgeo)) ![traceFrobT Vgeo,traceFrobZ Vgeo] (MvPolynomial.map σ P)))
    (valj : ∀ a, jGeo (wr (![traceFrobT E,traceFrobZ E] a)) = r' (![traceFrobT Vgeo,traceFrobZ Vgeo] a)) :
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
  haveI : IsLocalization.Away (algebraMap (pdInfinityRing A₀) VA₀ (traceFrobZ A₀)) SA₀ := by
    rw [← hZ]
    infer_instance
  obtain ⟨l,v,hl,hv,htt,hu⟩ := transport_integral_reduction (J:=SA₀) Egeo A ψ pull hpull ρ A₀
    cA₀ bA₀ dA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀ Vgeo ι shift fx fy l' r' F G hFinj hGinj ef eg fl gr
    t hshift act E eq₁ D₁ B₁ hd hbb wl wr iGeo jGeo hi hj σ tower basei vali basej valj
  exact transport_reference_from_reduction (SA₀:=SA₀) hp hq α β hρ ker card dvd A₀ Y₀ E eq₁ eq₂ sur
    aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀ e₀ he₀ hZ hm hov
    b' e' t' hb he ht wl wr surβ D₁ B₁ hd hbb l v hl hv htt hu
#print axioms transport_integral_reduction_reference
end Q484.Crystal
