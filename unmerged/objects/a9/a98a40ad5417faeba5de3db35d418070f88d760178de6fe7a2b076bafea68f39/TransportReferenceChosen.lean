import Q484.CrystalFull.TransportIntegralMapsWith
import Q484.CrystalFull.TransportReferenceGeoConclude
namespace Q484.Crystal
open Filter
universe u
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
theorem transport_reference_chosen {K : Type u} [NormedField K] [CompleteSpace K] [CharZero K] [IsUltrametricDist K]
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
    [IsDomain RA₀] (bA₀ : pdInfinityRing A₀) (e₀ dA₀ : A₀.CoordinateRing)
    (habA₀ : IsCoprime (traceFrobZ A₀) bA₀) (hcdA₀ : IsCoprime (traceFrobY A₀ * e₀) dA₀)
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
    [IsDomain RA₂] (bA₂ : pdInfinityRing A₂) (e₂ dA₂ : A₂.CoordinateRing)
    (habA₂ : IsCoprime (traceFrobZ A₂) bA₂) (hcdA₂ : IsCoprime (traceFrobY A₂ * e₂) dA₂)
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
    (hf : Function.Injective f)
    (eqV : E.map (algebraMap k geo) = V) (nd : d ≠ 0) (nb : b ≠ 0)
    (ρ : RA₀ →+* geo) (t : RA₀) (hs₀ : ρ t = q)
    (tower : (algebraMap k geo).comp (algebraMap RA₀ k) = ρ)
    (ρ₂ : RA₂ →+* geo) (t₂ : RA₂) (hs₂ : ρ₂ t₂ = q)
    (tower₂ : (algebraMap k geo).comp (algebraMap RA₂ k) = ρ₂)
    {F : Type u} [Field F] [Algebra RA₀ F] [Algebra RA₂ F]
    {P : Prop}
    [IsFractionRing RA₀ F] [IsFractionRing RA₂ F]
    (u₁ : (A₀.map (algebraMap RA₀ F)).toAffine.FunctionField →ₐ[F] (A₀.map (algebraMap RA₀ F)).toAffine.FunctionField)
    (hy₀ : traceGenericY (A₀.map (algebraMap RA₀ F)) ≠ 0)
    (i₀ : A₀.CoordinateRing →ₐ[RA₀] (A₀.map (algebraMap RA₀ F)).toAffine.FunctionField) (g₀ : pdInfinityRing A₀ →ₐ[RA₀] (A₀.map (algebraMap RA₀ F)).toAffine.FunctionField)
    (f₀ : pdAffineIntersection A₀ →ₐ[RA₀] (A₀.map (algebraMap RA₀ F)).toAffine.FunctionField)
    (ia₀ : ∀ x, f₀ (algebraMap A₀.CoordinateRing (pdAffineIntersection A₀) x) = i₀ x)
    (hx₀ : i₀ (traceFrobX A₀) = traceGenericX (A₀.map (algebraMap RA₀ F)))
    (iy₀ : i₀ (traceFrobY A₀) = traceGenericY (A₀.map (algebraMap RA₀ F)))
    (it₀ : g₀ (traceFrobT A₀) = traceGenericX (A₀.map (algebraMap RA₀ F))/traceGenericY (A₀.map (algebraMap RA₀ F)))
    (iz₀ : g₀ (traceFrobZ A₀) = (traceGenericY (A₀.map (algebraMap RA₀ F)))⁻¹)
    (given₀ : TransportReferenceIntegral RA₀ (traceGenericX (A₀.map (algebraMap RA₀ F))) (traceGenericY (A₀.map (algebraMap RA₀ F)))
      (u₁ (traceGenericX (A₀.map (algebraMap RA₀ F)))) (u₁ (traceGenericY (A₀.map (algebraMap RA₀ F))))
      (i₀ dA₀) (i₀ e₀) (g₀ bA₀) hm)
    (act₀ : ∀ {UA₀ : Type u} [CommRing UA₀] [Algebra RA₀ UA₀]
       [Algebra A₀.CoordinateRing UA₀] [IsScalarTower RA₀ A₀.CoordinateRing UA₀]
       [IsLocalization.Away dA₀ UA₀] (fA₀ : A₀.CoordinateRing →ₐ[RA₀] UA₀)
    (j : UA₀ →ₐ[RA₀] (A₀.map (algebraMap RA₀ F)).toAffine.FunctionField)
    (inj : Function.Injective j)
    (hjf : ∀ x, j (fA₀ x) = u₁ (algebraMap (A₀.map (algebraMap RA₀ F)).toAffine.CoordinateRing (A₀.map (algebraMap RA₀ F)).toAffine.FunctionField ((traceCurveExtension A₀ F).affine x)))
    (hj : ∀ x, j (algebraMap A₀.CoordinateRing UA₀ x) = algebraMap (A₀.map (algebraMap RA₀ F)).toAffine.CoordinateRing (A₀.map (algebraMap RA₀ F)).toAffine.FunctionField ((traceCurveExtension A₀ F).affine x)), TraceChartAction ρ
      (fun i => if i then pdLocY A₀ UA₀ + algebraMap RA₀ UA₀ t else pdLocX A₀ UA₀)
      (fun i => if i then fA₀ (traceFrobY A₀) + algebraMap RA₀ UA₀ t else fA₀ (traceFrobX A₀))
      Egeo Egeo ψ)
    (u₁' : (A₂.map (algebraMap RA₂ F)).toAffine.FunctionField →ₐ[F] (A₂.map (algebraMap RA₂ F)).toAffine.FunctionField)
    (hy₂ : traceGenericY (A₂.map (algebraMap RA₂ F)) ≠ 0)
    (i₂ : A₂.CoordinateRing →ₐ[RA₂] (A₂.map (algebraMap RA₂ F)).toAffine.FunctionField) (g₂ : pdInfinityRing A₂ →ₐ[RA₂] (A₂.map (algebraMap RA₂ F)).toAffine.FunctionField)
    (f₂ : pdAffineIntersection A₂ →ₐ[RA₂] (A₂.map (algebraMap RA₂ F)).toAffine.FunctionField)
    (ia₂ : ∀ x, f₂ (algebraMap A₂.CoordinateRing (pdAffineIntersection A₂) x) = i₂ x)
    (hx₂ : i₂ (traceFrobX A₂) = traceGenericX (A₂.map (algebraMap RA₂ F)))
    (iy₂ : i₂ (traceFrobY A₂) = traceGenericY (A₂.map (algebraMap RA₂ F)))
    (it₂ : g₂ (traceFrobT A₂) = traceGenericX (A₂.map (algebraMap RA₂ F))/traceGenericY (A₂.map (algebraMap RA₂ F)))
    (iz₂ : g₂ (traceFrobZ A₂) = (traceGenericY (A₂.map (algebraMap RA₂ F)))⁻¹)
    (given₂ : TransportReferenceIntegral RA₂ (traceGenericX (A₂.map (algebraMap RA₂ F))) (traceGenericY (A₂.map (algebraMap RA₂ F)))
      (u₁' (traceGenericX (A₂.map (algebraMap RA₂ F)))) (u₁' (traceGenericY (A₂.map (algebraMap RA₂ F))))
      (i₂ dA₂) (i₂ e₂) (g₂ bA₂) hm₂)
    (act₂ : ∀ {UA₂ : Type u} [CommRing UA₂] [Algebra RA₂ UA₂]
       [Algebra A₂.CoordinateRing UA₂] [IsScalarTower RA₂ A₂.CoordinateRing UA₂]
       [IsLocalization.Away dA₂ UA₂] (fA₂ : A₂.CoordinateRing →ₐ[RA₂] UA₂)
    (j' : UA₂ →ₐ[RA₂] (A₂.map (algebraMap RA₂ F)).toAffine.FunctionField)
    (inj : Function.Injective j')
    (hjf' : ∀ x, j' (fA₂ x) = u₁' (algebraMap (A₂.map (algebraMap RA₂ F)).toAffine.CoordinateRing (A₂.map (algebraMap RA₂ F)).toAffine.FunctionField ((traceCurveExtension A₂ F).affine x)))
    (hj' : ∀ x, j' (algebraMap A₂.CoordinateRing UA₂ x) = algebraMap (A₂.map (algebraMap RA₂ F)).toAffine.CoordinateRing (A₂.map (algebraMap RA₂ F)).toAffine.FunctionField ((traceCurveExtension A₂ F).affine x)), TraceChartAction ρ₂
      (fun i => if i then pdLocY A₂ UA₂ + algebraMap RA₂ UA₂ t₂ else pdLocX A₂ UA₂)
      (fun i => if i then fA₂ (traceFrobY A₂) + algebraMap RA₂ UA₂ t₂ else fA₂ (traceFrobX A₂))
      Egeo Egeo ψ)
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
  letI := trace_transport_overlap_localization A₀
  letI := trace_transport_overlap_localization A₂
  refine transport_integral_maps_with (K:=F) A₀ hy₀ u₁ given₀ bA₀ e₀ dA₀ i₀ g₀ f₀ ia₀ hx₀ iy₀ it₀ iz₀ rfl rfl rfl ?_
  intro VA₀ SA₀ UA₀ HA₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fA₀ gA₀ hA₀ hfA₀ hgA₀ j inj hjf hj
  have actA₀ := act₀ fA₀ j inj hjf hj
  refine transport_integral_maps_with (K:=F) A₂ hy₂ u₁' given₂ bA₂ e₂ dA₂ i₂ g₂ f₂ ia₂ hx₂ iy₂ it₂ iz₂ rfl rfl rfl ?_
  intro VA₂ SA₂ UA₂ HA₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fA₂ gA₂ hA₂ hfA₂ hgA₂ j' inj' hjf' hj'
  have actA₂ := act₂ fA₂ j' inj' hjf' hj'
  exact transport_reference_geo_conclude (F:=F)
    (SA₀:=SA₀) (SA₂:=SA₂) hq card dvd
    β sur₀ ker₀ Y₀ E eq b e d α hρ A₀ eq₁ sur (traceFrobZ A₀) bA₀ (traceFrobY A₀ * e₀) dA₀ habA₀ hcdA₀
    fA₀ gA₀ hA₀ hfA₀ hgA₀ e₀ rfl rfl hm hov hb he ht W hw
    α₂ hρ₂ A₂ eq₂ sur₂ (traceFrobZ A₂) bA₂ (traceFrobY A₂ * e₂) dA₂ habA₂ hcdA₂
    fA₂ gA₂ hA₂ hfA₂ hgA₂ e₂ rfl rfl hm₂ hov₂ hb₂ he₂a ht₂a
    Egeo A ψ pull hp V f q fx fy hf eqV nd nb
    ρ t hs₀ actA₀ tower ρ₂ t₂ hs₂ actA₂ tower₂
    u₁ j hjf hj u₁' j' hjf' hj' finish
#print axioms transport_reference_chosen
end Q484.Crystal
