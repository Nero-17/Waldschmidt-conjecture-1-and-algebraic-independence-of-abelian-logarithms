import Q484.CrystalFull.TransportReferenceCommon
namespace Q484.Crystal
open Filter
universe u
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
theorem transport_reference_conclude {K : Type u} [NormedField K] [CompleteSpace K] [CharZero K] [IsUltrametricDist K]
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
    (W : WeierstrassCurve.Affine (traceTransportBall K)) [W.IsElliptic] (hw : W = Y₀.map β) 
    {RA₂ : Type u} [CommRing RA₂] [Algebra RA₂ k]
      (α₂ : RA₂ →+* traceTransportBall K)
    (hρ₂ : ∀ x y, algebraMap RA₂ k x = algebraMap O k y → ‖(α₂ x : K) - (β y : K)‖ < 1)
    (A₂ : WeierstrassCurve.Affine RA₂) [A₂.IsElliptic]
    (eq₂ : A₂.map (algebraMap RA₂ k) = E)
    (sur₂ : Function.Surjective (algebraMap RA₂ k))
   {VA₂ SA₂ UA₂ HA₂ : Type u} [CommRing VA₂] [CommRing SA₂]
  [CommRing UA₂] [CommRing HA₂]
  [Algebra RA₂ VA₂] [Algebra RA₂ SA₂]
  [Algebra RA₂ UA₂] [Algebra RA₂ HA₂]
  [Algebra A₂.CoordinateRing SA₂] [Algebra (pdInfinityRing A₂) SA₂] [Algebra VA₂ SA₂] [Algebra (pdAffineIntersection A₂) SA₂] [Algebra (pdInfinityRing A₂) VA₂]
  [IsScalarTower RA₂ A₂.CoordinateRing SA₂] [IsScalarTower RA₂ (pdInfinityRing A₂) SA₂] [IsScalarTower RA₂ VA₂ SA₂]
  [IsScalarTower RA₂ (pdAffineIntersection A₂) SA₂] [IsScalarTower RA₂ (pdInfinityRing A₂) VA₂]
  [IsScalarTower A₂.CoordinateRing (pdAffineIntersection A₂) SA₂] [IsScalarTower (pdInfinityRing A₂) (pdAffineIntersection A₂) SA₂] [IsScalarTower (pdInfinityRing A₂) VA₂ SA₂]
  [Algebra VA₂ HA₂] [Algebra A₂.CoordinateRing HA₂] [Algebra UA₂ HA₂] [Algebra SA₂ HA₂] [Algebra A₂.CoordinateRing UA₂]
  [IsScalarTower RA₂ VA₂ HA₂] [IsScalarTower RA₂ A₂.CoordinateRing HA₂] [IsScalarTower RA₂ UA₂ HA₂]
  [IsScalarTower RA₂ SA₂ HA₂] [IsScalarTower RA₂ A₂.CoordinateRing UA₂]
  [IsScalarTower VA₂ SA₂ HA₂] [IsScalarTower A₂.CoordinateRing SA₂ HA₂] [IsScalarTower A₂.CoordinateRing UA₂ HA₂]
  (aA₂ bA₂ : (pdInfinityRing A₂)) (cA₂ dA₂ : A₂.CoordinateRing)
  [IsLocalization.Away aA₂ (pdAffineIntersection A₂)] [IsLocalization.Away bA₂ VA₂]
  [IsLocalization.Away (aA₂*bA₂) SA₂] [IsLocalization.Away (algebraMap (pdInfinityRing A₂) VA₂ aA₂) SA₂]
  [IsLocalization.Away cA₂ SA₂] [IsLocalization.Away dA₂ UA₂]
  [IsLocalization.Away (cA₂*dA₂) HA₂] [IsLocalization.Away (algebraMap A₂.CoordinateRing UA₂ cA₂) HA₂]
    (habA₂ : IsCoprime aA₂ bA₂) (hcdA₂ : IsCoprime cA₂ dA₂)
    (fA₂ : A₂.CoordinateRing →ₐ[RA₂] UA₂) (gA₂ : (pdInfinityRing A₂) →ₐ[RA₂] VA₂) (hA₂ : (pdAffineIntersection A₂) →ₐ[RA₂] HA₂)
    (hfA₂ : ∀ x, hA₂ (algebraMap A₂.CoordinateRing (pdAffineIntersection A₂) x) = algebraMap UA₂ HA₂ (fA₂ x))
    (hgA₂ : ∀ y, hA₂ (algebraMap (pdInfinityRing A₂) (pdAffineIntersection A₂) y) = algebraMap VA₂ HA₂ (gA₂ y))
    (e₂ : A₂.CoordinateRing) (he₂ : cA₂ = traceFrobY A₂ * e₂)
    (hZ₂ : aA₂ = traceFrobZ A₂)
    (hm₂ : ℕ) (hov₂ : traceTransportOverlapMap A₂ bA₂ =
      algebraMap A₂.CoordinateRing (pdAffineIntersection A₂) e₂ ^ 3 *
        traceTransportOverlapMap A₂ (traceFrobZ A₂) ^ hm₂)
    (hb₂ : HEq ((traceCurveExtension A₂ k).infinity bA₂) b)
    (he₂a : HEq ((traceCurveExtension A₂ k).affine e₂) e)
    (ht₂a : HEq ((traceCurveExtension A₂ k).affine dA₂) d)
    {geo : Type u} [Field geo] [DecidableEq geo] [Infinite geo] [IsAlgClosed geo] [Algebra k geo] (Egeo : WeierstrassCurve geo) [Egeo.IsElliptic]
    [DecidableEq Egeo.toAffine.FunctionField] (A : TraceAtlas Egeo.toAffine)
    (ψ : AddMonoid.End Egeo.toAffine.Point)
    (pull : Egeo.toAffine.FunctionField →ₐ[geo] Egeo.toAffine.FunctionField)
    (hp : tracePullEval A ψ pull)
    (V : WeierstrassCurve.Affine geo) (f : pdAffineIntersection V →ₐ[geo] Egeo.toAffine.FunctionField)
    (q : geo)
    (fx : f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobX V)) = traceGenericX Egeo.toAffine)
    (fy : f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobY V)) =
      traceGenericY Egeo.toAffine - algebraMap geo Egeo.toAffine.FunctionField q)
    (hf : Function.Injective f) (b' : pdInfinityRing V) (d' : V.CoordinateRing)
   {Y JW X S : Type u} [CommRing Y] [CommRing JW] [CommRing X] [CommRing S]
   [Algebra geo Y] [Algebra geo JW] [Algebra geo X] [Algebra geo S]
   [Algebra V.CoordinateRing JW] [Algebra (pdInfinityRing V) JW] [Algebra Y JW]
   [Algebra (pdAffineIntersection V) JW] [Algebra (pdInfinityRing V) Y]
   [IsScalarTower geo (pdAffineIntersection V) JW] [IsScalarTower geo (pdInfinityRing V) Y]
   [IsScalarTower V.CoordinateRing (pdAffineIntersection V) JW]
   [IsScalarTower (pdInfinityRing V) (pdAffineIntersection V) JW] [IsScalarTower (pdInfinityRing V) Y JW]
   [Algebra Y S] [Algebra V.CoordinateRing S] [Algebra X S] [Algebra JW S] [Algebra V.CoordinateRing X]
   [IsScalarTower geo Y S] [IsScalarTower geo V.CoordinateRing S] [IsScalarTower geo X S]
   [IsScalarTower geo JW S] [IsScalarTower geo V.CoordinateRing X]
   [IsScalarTower Y JW S] [IsScalarTower V.CoordinateRing JW S] [IsScalarTower V.CoordinateRing X S]
   [IsLocalization.Away b' Y] [IsLocalization.Away d' X]
    (l' : V.CoordinateRing →ₐ[geo] X) (r' : pdInfinityRing V →ₐ[geo] Y) (w : pdAffineIntersection V →ₐ[geo] S)
    (hl' : ∀ x, w (algebraMap V.CoordinateRing (pdAffineIntersection V) x) = algebraMap X S (l' x))
    (hr' : ∀ x, w (algebraMap (pdInfinityRing V) (pdAffineIntersection V) x) = algebraMap Y S (r' x))
    (G₀ : S →ₐ[geo] Egeo.toAffine.FunctionField)
    (eg₀ : ∀ x, G₀ (algebraMap V.CoordinateRing S x) = f (algebraMap V.CoordinateRing (pdAffineIntersection V) x))
    (gw : ∀ x, G₀ (w x) = pull (f x))
    (eqV : E.map (algebraMap k geo) = V)
    (hd' : (traceCurveExtension E geo).affine d ≍ d')
    (hb' : (traceCurveExtension E geo).infinity b ≍ b')
    (ρ : RA₀ →+* geo) (t : RA₀) (hs₀ : ρ t = q)
    (act : TraceChartAction ρ
      (fun i => if i then pdLocY A₀ UA₀ + algebraMap RA₀ UA₀ t else pdLocX A₀ UA₀)
      (fun i => if i then fA₀ (traceFrobY A₀) + algebraMap RA₀ UA₀ t else fA₀ (traceFrobX A₀))
      Egeo Egeo ψ)
    (tower : (algebraMap k geo).comp (algebraMap RA₀ k) = ρ)
    (ρ₂ : RA₂ →+* geo) (t₂ : RA₂) (hs₂ : ρ₂ t₂ = q)
    (act₂ : TraceChartAction ρ₂
      (fun i => if i then pdLocY A₂ UA₂ + algebraMap RA₂ UA₂ t₂ else pdLocX A₂ UA₂)
      (fun i => if i then fA₂ (traceFrobY A₂) + algebraMap RA₂ UA₂ t₂ else fA₂ (traceFrobX A₂))
      Egeo Egeo ψ)
    (tower₂ : (algebraMap k geo).comp (algebraMap RA₂ k) = ρ₂)
    {F : Type u} [Field F] [Algebra RA₀ F] [Algebra RA₂ F]
    {P : Prop}
    (u₁ : (A₀.map (algebraMap RA₀ F)).toAffine.FunctionField →ₐ[F] (A₀.map (algebraMap RA₀ F)).toAffine.FunctionField)
    (j : UA₀ →ₐ[RA₀] (A₀.map (algebraMap RA₀ F)).toAffine.FunctionField)
    (hjf : ∀ x, j (fA₀ x) = u₁ (algebraMap (A₀.map (algebraMap RA₀ F)).toAffine.CoordinateRing (A₀.map (algebraMap RA₀ F)).toAffine.FunctionField ((traceCurveExtension A₀ F).affine x)))
    (hj : ∀ x, j (algebraMap A₀.CoordinateRing UA₀ x) = algebraMap (A₀.map (algebraMap RA₀ F)).toAffine.CoordinateRing (A₀.map (algebraMap RA₀ F)).toAffine.FunctionField ((traceCurveExtension A₀ F).affine x))
    (u₁' : (A₂.map (algebraMap RA₂ F)).toAffine.FunctionField →ₐ[F] (A₂.map (algebraMap RA₂ F)).toAffine.FunctionField)
    (j' : UA₂ →ₐ[RA₂] (A₂.map (algebraMap RA₂ F)).toAffine.FunctionField)
    (hjf' : ∀ x, j' (fA₂ x) = u₁' (algebraMap (A₂.map (algebraMap RA₂ F)).toAffine.CoordinateRing (A₂.map (algebraMap RA₂ F)).toAffine.FunctionField ((traceCurveExtension A₂ F).affine x)))
    (hj' : ∀ x, j' (algebraMap A₂.CoordinateRing UA₂ x) = algebraMap (A₂.map (algebraMap RA₂ F)).toAffine.CoordinateRing (A₂.map (algebraMap RA₂ F)).toAffine.FunctionField ((traceCurveExtension A₂ F).affine x))
    (finish :
      let D₁ := A₀.map (algebraMap RA₀ F)
      let D₁' := A₂.map (algebraMap RA₂ F)
        ∀ (Z : ∀ n : ℕ,
          let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
          {X : Matrix (Fin 2) (Fin 2) (traceTransportBall K ⧸ J) //
            TransportReferenceValue (traceTransportPadicPD p _) p (n+1)
              (W.map (Ideal.Quotient.mk J)) X}),
        ∀    {VT ST UT ZT : Type u} [CommRing VT] [CommRing ST]
      [CommRing UT] [CommRing ZT]
      [Algebra RA₀ VT] [Algebra RA₀ ST]
      [Algebra RA₀ UT] [Algebra RA₀ ZT]
      [Algebra A₀.CoordinateRing ST] [Algebra (pdInfinityRing A₀) ST] [Algebra VT ST] [Algebra (pdAffineIntersection A₀) ST] [Algebra (pdInfinityRing A₀) VT]
      [IsScalarTower RA₀ A₀.CoordinateRing ST] [IsScalarTower RA₀ (pdInfinityRing A₀) ST] [IsScalarTower RA₀ VT ST]
      [IsScalarTower RA₀ (pdAffineIntersection A₀) ST] [IsScalarTower RA₀ (pdInfinityRing A₀) VT]
      [IsScalarTower A₀.CoordinateRing (pdAffineIntersection A₀) ST] [IsScalarTower (pdInfinityRing A₀) (pdAffineIntersection A₀) ST] [IsScalarTower (pdInfinityRing A₀) VT ST]
      [Algebra VT ZT] [Algebra A₀.CoordinateRing ZT] [Algebra UT ZT] [Algebra ST ZT] [Algebra A₀.CoordinateRing UT]
      [IsScalarTower RA₀ VT ZT] [IsScalarTower RA₀ A₀.CoordinateRing ZT] [IsScalarTower RA₀ UT ZT]
      [IsScalarTower RA₀ ST ZT] [IsScalarTower RA₀ A₀.CoordinateRing UT]
      [IsScalarTower VT ST ZT] [IsScalarTower A₀.CoordinateRing ST ZT] [IsScalarTower A₀.CoordinateRing UT ZT]
  (aT bT : (pdInfinityRing A₀)) (cT dT : A₀.CoordinateRing)
      [IsLocalization.Away aT (pdAffineIntersection A₀)] [IsLocalization.Away bT VT]
      [IsLocalization.Away (aT*bT) ST] [IsLocalization.Away (algebraMap (pdInfinityRing A₀) VT aT) ST]
      [IsLocalization.Away cT ST] [IsLocalization.Away dT UT]
      [IsLocalization.Away (cT*dT) ZT] [IsLocalization.Away (algebraMap A₀.CoordinateRing UT cT) ZT]
    (habT : IsCoprime aT bT) (hcdT : IsCoprime cT dT)
    (fT : A₀.CoordinateRing →ₐ[RA₀] UT) (gT : (pdInfinityRing A₀) →ₐ[RA₀] VT) (hT : (pdAffineIntersection A₀) →ₐ[RA₀] ZT)
    (hfT : ∀ x, hT (algebraMap A₀.CoordinateRing (pdAffineIntersection A₀) x) = algebraMap UT ZT (fT x))
    (hgT : ∀ y, hT (algebraMap (pdInfinityRing A₀) (pdAffineIntersection A₀) y) = algebraMap VT ZT (gT y))
          (j : UT →ₐ[RA₀] D₁.toAffine.FunctionField),
          (∀ x, j (fT x) = u₁ (algebraMap D₁.toAffine.CoordinateRing D₁.toAffine.FunctionField ((traceCurveExtension A₀ F).affine x))) →
          (∀ x, j (algebraMap A₀.CoordinateRing UT x) = algebraMap D₁.toAffine.CoordinateRing D₁.toAffine.FunctionField ((traceCurveExtension A₀ F).affine x)) →
          let X₀ := transportLiftMatrix (traceTransportBasis A₀).equiv (traceTransportBasis A₀).equiv
            (transportDoublePull RA₀ A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀)
              VT ST UT ZT aT bT cT dT habT hcdT fT gT hT hfT hgT)
          (∀ᶠ m : ℕ in atTop, (∀ n : ℕ,
            let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
            let π := Ideal.Quotient.mk J
            letI : Algebra RA₀ (traceTransportBall K ⧸ J) := (π.comp α).toAlgebra
            TransportDoubleSource (traceTransportPadicPD p _) (n+1)
              (A₀.map (algebraMap RA₀ (traceTransportBall K ⧸ J))) (W.map π) p (r*m)
              (X₀.map (algebraMap RA₀ (traceTransportBall K ⧸ J))) (Z n).val)) →
        ∀    {VT' ST' UT' ZT' : Type u} [CommRing VT'] [CommRing ST']
      [CommRing UT'] [CommRing ZT']
      [Algebra RA₂ VT'] [Algebra RA₂ ST']
      [Algebra RA₂ UT'] [Algebra RA₂ ZT']
      [Algebra A₂.CoordinateRing ST'] [Algebra (pdInfinityRing A₂) ST'] [Algebra VT' ST'] [Algebra (pdAffineIntersection A₂) ST'] [Algebra (pdInfinityRing A₂) VT']
      [IsScalarTower RA₂ A₂.CoordinateRing ST'] [IsScalarTower RA₂ (pdInfinityRing A₂) ST'] [IsScalarTower RA₂ VT' ST']
      [IsScalarTower RA₂ (pdAffineIntersection A₂) ST'] [IsScalarTower RA₂ (pdInfinityRing A₂) VT']
      [IsScalarTower A₂.CoordinateRing (pdAffineIntersection A₂) ST'] [IsScalarTower (pdInfinityRing A₂) (pdAffineIntersection A₂) ST'] [IsScalarTower (pdInfinityRing A₂) VT' ST']
      [Algebra VT' ZT'] [Algebra A₂.CoordinateRing ZT'] [Algebra UT' ZT'] [Algebra ST' ZT'] [Algebra A₂.CoordinateRing UT']
      [IsScalarTower RA₂ VT' ZT'] [IsScalarTower RA₂ A₂.CoordinateRing ZT'] [IsScalarTower RA₂ UT' ZT']
      [IsScalarTower RA₂ ST' ZT'] [IsScalarTower RA₂ A₂.CoordinateRing UT']
      [IsScalarTower VT' ST' ZT'] [IsScalarTower A₂.CoordinateRing ST' ZT'] [IsScalarTower A₂.CoordinateRing UT' ZT']
  (aT' bT' : (pdInfinityRing A₂)) (cT' dT' : A₂.CoordinateRing)
      [IsLocalization.Away aT' (pdAffineIntersection A₂)] [IsLocalization.Away bT' VT']
      [IsLocalization.Away (aT'*bT') ST'] [IsLocalization.Away (algebraMap (pdInfinityRing A₂) VT' aT') ST']
      [IsLocalization.Away cT' ST'] [IsLocalization.Away dT' UT']
      [IsLocalization.Away (cT'*dT') ZT'] [IsLocalization.Away (algebraMap A₂.CoordinateRing UT' cT') ZT']
    (habT' : IsCoprime aT' bT') (hcdT' : IsCoprime cT' dT')
    (fT' : A₂.CoordinateRing →ₐ[RA₂] UT') (gT' : (pdInfinityRing A₂) →ₐ[RA₂] VT') (hT' : (pdAffineIntersection A₂) →ₐ[RA₂] ZT')
    (hfT' : ∀ x, hT' (algebraMap A₂.CoordinateRing (pdAffineIntersection A₂) x) = algebraMap UT' ZT' (fT' x))
    (hgT' : ∀ y, hT' (algebraMap (pdInfinityRing A₂) (pdAffineIntersection A₂) y) = algebraMap VT' ZT' (gT' y))
          (j' : UT' →ₐ[RA₂] D₁'.toAffine.FunctionField),
          (∀ x, j' (fT' x) = u₁' (algebraMap D₁'.toAffine.CoordinateRing D₁'.toAffine.FunctionField ((traceCurveExtension A₂ F).affine x))) →
          (∀ x, j' (algebraMap A₂.CoordinateRing UT' x) = algebraMap D₁'.toAffine.CoordinateRing D₁'.toAffine.FunctionField ((traceCurveExtension A₂ F).affine x)) →
          let X₀' := transportLiftMatrix (traceTransportBasis A₂).equiv (traceTransportBasis A₂).equiv
            (transportDoublePull RA₂ A₂.CoordinateRing (pdInfinityRing A₂) (pdAffineIntersection A₂)
              VT' ST' UT' ZT' aT' bT' cT' dT' habT' hcdT' fT' gT' hT' hfT' hgT')
          (∀ᶠ m : ℕ in atTop, (∀ n : ℕ,
            let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
            let π := Ideal.Quotient.mk J
            letI : Algebra RA₂ (traceTransportBall K ⧸ J) := (π.comp α₂).toAlgebra
            TransportDoubleSource (traceTransportPadicPD p _) (n+1)
              (A₂.map (algebraMap RA₂ (traceTransportBall K ⧸ J))) (W.map π) p (r*m)
              (X₀'.map (algebraMap RA₂ (traceTransportBall K ⧸ J))) (Z n).val)) →
          P) : P := by
  obtain ⟨Z,hs,ht'⟩ := transport_reference_common
    (SA₀:=SA₀) (SA₂:=SA₂) (JW:=JW) hq card dvd
    β sur₀ ker₀ Y₀ E eq b e d α hρ A₀ eq₁ sur aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀
    fA₀ gA₀ hA₀ hfA₀ hgA₀ e₀ he₀ hZ hm hov hb he ht W hw
    α₂ hρ₂ A₂ eq₂ sur₂ aA₂ bA₂ cA₂ dA₂ habA₂ hcdA₂
    fA₂ gA₂ hA₂ hfA₂ hgA₂ e₂ he₂ hZ₂ hm₂ hov₂ hb₂ he₂a ht₂a
    Egeo A ψ pull hp V f q fx fy hf b' d' l' r' w hl' hr' G₀ eg₀ gw eqV hd' hb'
    ρ t hs₀ act tower ρ₂ t₂ hs₂ act₂ tower₂
  exact finish Z (ST:=SA₀) aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀ j hjf hj hs
    (ST':=SA₂) aA₂ bA₂ cA₂ dA₂ habA₂ hcdA₂ fA₂ gA₂ hA₂ hfA₂ hgA₂ j' hjf' hj' ht'
#print axioms transport_reference_conclude
end Q484.Crystal
