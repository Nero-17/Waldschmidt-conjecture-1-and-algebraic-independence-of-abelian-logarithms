import Q484.CrystalFull.TransportReferenceGlued
import Q484.CrystalFull.TransportReferenceEndpoint
namespace Q484.Crystal
open Filter IsLocalRing Q484.CrystalFull
universe u
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
theorem transport_reference_pair {K : Type u} [NormedField K] [CompleteSpace K] [CharZero K] [IsUltrametricDist K]
    {O k : Type u} [CommRing O] [Field k] [Finite k] [Algebra O k] {p : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
    {r δ : ℕ} (hq : 1 < p^r) (card : Nat.card k = p^δ) (dvd : δ ∣ r)
    (β : O →+* traceTransportBall K)
    (sur₀ : Function.Surjective (algebraMap O k))
    (ker₀ : RingHom.ker (algebraMap O k) = Ideal.span {(p:O)})
    (Y₀ : WeierstrassCurve.Affine O) [Y₀.IsElliptic]
    (E : WeierstrassCurve.Affine k) (eq : Y₀.map (algebraMap O k) = E)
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
    (hb₂ : HEq ((traceCurveExtension A₀ k).infinity bA₀) ((traceCurveExtension A₂ k).infinity bA₂))
    (he₂a : HEq ((traceCurveExtension A₀ k).affine e₀) ((traceCurveExtension A₂ k).affine e₂))
    (ht₂a : HEq ((traceCurveExtension A₀ k).affine dA₀) ((traceCurveExtension A₂ k).affine dA₂))
    {F : Type u} [Field F] [DecidableEq F] [Infinite F] [IsAlgClosed F]
    (U : ValuationSubring F) [DecidableEq (ResidueField U)] [Infinite (ResidueField U)]
    [IsAlgClosed (ResidueField U)] [Algebra k (ResidueField U)]
    (D : WeierstrassCurve (ResidueField U)) [D.IsElliptic]
    [DecidableEq D.toAffine.FunctionField] (A : TraceAtlas D.toAffine)
    (ψ : AddMonoid.End D.toAffine.Point) (rat : TraceRationalMap ψ) (ne : ψ ≠ 0)
    (n : ℕ) (pull : D.toAffine.FunctionField →ₐ[ResidueField U] D.toAffine.FunctionField)
    (hp : tracePullEval A (ψ^n) pull)
    (q : ResidueField U) (eqV : E.map (algebraMap k (ResidueField U)) = (transportVertical q • D).toAffine)
    {P : Prop}
    (L₀ : WeierstrassCurve F) [L₀.IsElliptic] [DecidableEq L₀.toAffine.FunctionField]
    (a₀ : AddMonoid.End L₀.toAffine.Point)
    (T₀ : Bool × Bool → MvPolynomial Bool F) (g₀ : represents L₀ T₀ a₀)
    (red₀ : L₀.toAffine.Point →+ D.toAffine.Point) (sr₀ : Function.Surjective red₀)
    (spec₀ : TracePointResidue (B := ↥U) U.toSubring.subtype (residue U) L₀ D red₀)
    (comm₀ : ∀ n : ℕ, ∀ x, red₀ ((a₀^n) x) = (ψ^n) (red₀ x))
    (atlas₀ : TraceAtlas L₀.toAffine)
    (p₀ : L₀.toAffine.FunctionField →ₐ[F] L₀.toAffine.FunctionField)
    (hp₀ : tracePullEval atlas₀ (a₀^n) p₀)
    (W₀ : WeierstrassCurve U) (ge₀ : W₀.map (algebraMap U F) = L₀) (gd₀ : W₀.map (residue U) = D)
    [Algebra RA₀ U] [Algebra RA₀ F] [IsFractionRing RA₀ F]
    (tw₀ : ∀ r, algebraMap RA₀ F r = algebraMap U F (algebraMap RA₀ U r))
    (t₀ : RA₀) (hs₀ : residue U (algebraMap RA₀ U t₀) = q)
    (tower₀ : (algebraMap k (ResidueField U)).comp (algebraMap RA₀ k) =
      (residue U).comp (algebraMap RA₀ U))
    (m₀ : (A₀.map (algebraMap RA₀ F)).FunctionField ≃ₐ[F] L₀.toAffine.FunctionField)
    (u₁ : (A₀.map (algebraMap RA₀ F)).FunctionField →ₐ[F] (A₀.map (algebraMap RA₀ F)).FunctionField)
    (hx₀ : m₀ (traceGenericX (A₀.map (algebraMap RA₀ F))) = traceGenericX L₀.toAffine)
    (hy₀ : m₀ (traceGenericY (A₀.map (algebraMap RA₀ F))) = traceGenericY L₀.toAffine -
      algebraMap F L₀.toAffine.FunctionField (algebraMap RA₀ F t₀))
    (co₀ : p₀.comp m₀.toAlgHom = m₀.toAlgHom.comp u₁)
    (graphs₀ :
    letI : Algebra RA₀ L₀.toAffine.FunctionField :=
      ((algebraMap F L₀.toAffine.FunctionField).comp (algebraMap RA₀ F)).toAlgebra
    let x := traceGenericX L₀.toAffine
    let y := traceGenericY L₀.toAffine - algebraMap F L₀.toAffine.FunctionField (algebraMap RA₀ F t₀)
    ∃ (i : A₀.CoordinateRing →ₐ[RA₀] L₀.toAffine.FunctionField)
      (k : pdInfinityRing A₀ →ₐ[RA₀] L₀.toAffine.FunctionField)
      (j : pdAffineIntersection A₀ →ₐ[RA₀] L₀.toAffine.FunctionField),
    (∀ a₀, j (algebraMap A₀.CoordinateRing (pdAffineIntersection A₀) a₀) = i a₀) ∧
    i (traceFrobX A₀) = x ∧ i (traceFrobY A₀) = y ∧
    k (traceFrobT A₀) = x/y ∧ k (traceFrobZ A₀) = y⁻¹ ∧
    TransportReferenceIntegral RA₀ x y (p₀ x) (p₀ y) (i dA₀) (i e₀) (k bA₀) hm)
    (L₂ : WeierstrassCurve F) [L₂.IsElliptic] [DecidableEq L₂.toAffine.FunctionField]
    (a₂ : AddMonoid.End L₂.toAffine.Point)
    (T₂ : Bool × Bool → MvPolynomial Bool F) (g₂ : represents L₂ T₂ a₂)
    (red₂ : L₂.toAffine.Point →+ D.toAffine.Point) (sr₂ : Function.Surjective red₂)
    (spec₂ : TracePointResidue (B := ↥U) U.toSubring.subtype (residue U) L₂ D red₂)
    (comm₂ : ∀ n : ℕ, ∀ x, red₂ ((a₂^n) x) = (ψ^n) (red₂ x))
    (atlas₂ : TraceAtlas L₂.toAffine)
    (p₂ : L₂.toAffine.FunctionField →ₐ[F] L₂.toAffine.FunctionField)
    (hp₂ : tracePullEval atlas₂ (a₂^n) p₂)
    (W₂ : WeierstrassCurve U) (ge₂ : W₂.map (algebraMap U F) = L₂) (gd₂ : W₂.map (residue U) = D)
    [Algebra RA₂ U] [Algebra RA₂ F] [IsFractionRing RA₂ F]
    (tw₂ : ∀ r, algebraMap RA₂ F r = algebraMap U F (algebraMap RA₂ U r))
    (t₂ : RA₂) (hs₂ : residue U (algebraMap RA₂ U t₂) = q)
    (tower₂ : (algebraMap k (ResidueField U)).comp (algebraMap RA₂ k) =
      (residue U).comp (algebraMap RA₂ U))
    (m₂ : (A₂.map (algebraMap RA₂ F)).FunctionField ≃ₐ[F] L₂.toAffine.FunctionField)
    (u₁' : (A₂.map (algebraMap RA₂ F)).FunctionField →ₐ[F] (A₂.map (algebraMap RA₂ F)).FunctionField)
    (hx₂ : m₂ (traceGenericX (A₂.map (algebraMap RA₂ F))) = traceGenericX L₂.toAffine)
    (hy₂ : m₂ (traceGenericY (A₂.map (algebraMap RA₂ F))) = traceGenericY L₂.toAffine -
      algebraMap F L₂.toAffine.FunctionField (algebraMap RA₂ F t₂))
    (co₂ : p₂.comp m₂.toAlgHom = m₂.toAlgHom.comp u₁')
    (graphs₂ :
    letI : Algebra RA₂ L₂.toAffine.FunctionField :=
      ((algebraMap F L₂.toAffine.FunctionField).comp (algebraMap RA₂ F)).toAlgebra
    let x := traceGenericX L₂.toAffine
    let y := traceGenericY L₂.toAffine - algebraMap F L₂.toAffine.FunctionField (algebraMap RA₂ F t₂)
    ∃ (i : A₂.CoordinateRing →ₐ[RA₂] L₂.toAffine.FunctionField)
      (k : pdInfinityRing A₂ →ₐ[RA₂] L₂.toAffine.FunctionField)
      (j : pdAffineIntersection A₂ →ₐ[RA₂] L₂.toAffine.FunctionField),
    (∀ a₂, j (algebraMap A₂.CoordinateRing (pdAffineIntersection A₂) a₂) = i a₂) ∧
    i (traceFrobX A₂) = x ∧ i (traceFrobY A₂) = y ∧
    k (traceFrobT A₂) = x/y ∧ k (traceFrobZ A₂) = y⁻¹ ∧
    TransportReferenceIntegral RA₂ x y (p₂ x) (p₂ y) (i dA₂) (i e₂) (k bA₂) hm₂)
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
  letI : Algebra RA₀ L₀.toAffine.FunctionField :=
    ((algebraMap F L₀.toAffine.FunctionField).comp (algebraMap RA₀ F)).toAlgebra
  obtain ⟨i₀,k₀,j₀,ia₀,ix₀,iy₀,gt₀,gz₀,in₀⟩ := graphs₀
  obtain ⟨ny₀,I₀,G₀,J₀,ha₀,xx₀,yy₀,tt₀,zz₀,given₀,act₀⟩ :=
    transport_vertical_reference_endpoint (R:=RA₀) U L₀ D a₀ ψ T₀ g₀ rat ne red₀ sr₀ spec₀ comm₀
      n atlas₀ p₀ hp₀ W₀ ge₀ gd₀ tw₀ A₀ dA₀ t₀ m₀ u₁ hx₀ hy₀ co₀ bA₀ e₀ hm
      i₀ k₀ j₀ ia₀ ix₀ iy₀ gt₀ gz₀ in₀
  letI : Algebra RA₂ L₂.toAffine.FunctionField :=
    ((algebraMap F L₂.toAffine.FunctionField).comp (algebraMap RA₂ F)).toAlgebra
  obtain ⟨i₂,k₂,j₂,ia₂,ix₂,iy₂,gt₂,gz₂,in₂⟩ := graphs₂
  obtain ⟨ny₂,I₂,G₂,J₂,ha₂,xx₂,yy₂,tt₂,zz₂,given₂,act₂⟩ :=
    transport_vertical_reference_endpoint (R:=RA₂) U L₂ D a₂ ψ T₂ g₂ rat ne red₂ sr₂ spec₂ comm₂
      n atlas₂ p₂ hp₂ W₂ ge₂ gd₂ tw₂ A₂ dA₂ t₂ m₂ u₁' hx₂ hy₂ co₂ bA₂ e₂ hm₂
      i₂ k₂ j₂ ia₂ ix₂ iy₂ gt₂ gz₂ in₂
  exact transport_reference_glued (F:=F) hq card dvd β sur₀ ker₀ Y₀ E eq
    α hρ A₀ eq₁ sur bA₀ e₀ dA₀ habA₀ hcdA₀ hm hov W hw
    α₂ hρ₂ A₂ eq₂ sur₂ bA₂ e₂ dA₂ habA₂ hcdA₂ hm₂ hov₂ hb₂ he₂a ht₂a
    D A (ψ^n) pull hp q eqV _ t₀ hs₀ tower₀ _ t₂ hs₂ tower₂
    u₁ ny₀ I₀ G₀ J₀ ha₀ xx₀ yy₀ tt₀ zz₀ given₀ act₀
    u₁' ny₂ I₂ G₂ J₂ ha₂ xx₂ yy₂ tt₂ zz₂ given₂ act₂ finish
#print axioms transport_reference_pair
end Q484.Crystal
