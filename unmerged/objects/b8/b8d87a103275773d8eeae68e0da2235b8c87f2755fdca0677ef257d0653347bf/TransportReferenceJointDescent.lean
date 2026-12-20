import Q484.CrystalFull.TransportReferencePair
import Q484.CrystalFull.TransportOpenBezoutStart
import Q484.CrystalFull.TransportOpenBezoutFraction
import Q484.CrystalFull.TransportIntegralReductionCommon
namespace Q484.Crystal
open Filter IsLocalRing Q484.CrystalFull
universe u
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
theorem transport_reference_joint_descent {K : Type u} [NormedField K] [CompleteSpace K] [CharZero K] [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
    {F : Type u} [Field F] [DecidableEq F] [Infinite F] [IsAlgClosed F]
    (U : ValuationSubring F) [DecidableEq (ResidueField U)] [Infinite (ResidueField U)]
    [IsAlgClosed (ResidueField U)] [CharZero F]
    [CharP (ResidueField (traceTransportBall K)) p]
    (D : WeierstrassCurve (ResidueField U)) [D.IsElliptic]
    [DecidableEq D.toAffine.FunctionField] (A : TraceAtlas D.toAffine)
    (ψ : AddMonoid.End D.toAffine.Point) (rat : TraceRationalMap ψ) (ne : ψ ≠ 0)
    (n : ℕ) (pull : D.toAffine.FunctionField →ₐ[ResidueField U] D.toAffine.FunctionField)
    (hp : tracePullEval A (ψ^n) pull)
    (q : ResidueField U) (c : U) (hc : residue U c = q)
    (α : U →+* traceTransportBall K) [IsLocalHom α]
    (k : Subfield (ResidueField (traceTransportBall K))) [Finite k]
    (sur : Function.Surjective (transportPreimageMap ((ResidueField.map α).comp (residue U)) k))
    (mem : c ∈ transportPreimage ((ResidueField.map α).comp (residue U)) k)
    {r : ℕ} (hq : 1 < p^r) (card : Nat.card k = p^r)
    (R : Subalgebra ℤ_[p] (traceTransportBall K)) (γ : R →+* k)
    (ss : Function.Surjective γ) (kk : RingHom.ker γ = Ideal.span {(p:R)})
    (red : ∀ z, k.subtype (γ z) = residue (traceTransportBall K) z.val)
    (J₀ : WeierstrassCurve R) [J₀.IsElliptic]
    (hf : ∀ x, ‖((traceTransportBall K).subtype.comp R.val.toRingHom) x‖ ≤ 1)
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
    :
    let S := transportPreimage ((ResidueField.map α).comp (residue U)) k
    letI : Algebra S k := (transportPreimageMap ((ResidueField.map α).comp (residue U)) k).toAlgebra
    letI : Algebra R k := γ.toAlgebra
    let W := (jetModelUniversal J₀).map (traceIntegralConstant ((traceTransportBall K).subtype.comp R.val.toRingHom) hf)
    ∀ (A₀ A₂ : WeierstrassCurve.Affine S) [A₀.IsElliptic] [A₂.IsElliptic]
    (ha : A₀.map S.subtype = transportVertical c • W₀)
    (ha₂ : A₂.map S.subtype = transportVertical c • W₂)
    (eq : J₀.map γ = A₀.map (algebraMap S k))
    (bA₀ : pdInfinityRing A₀) (e₀ dA₀ : A₀.CoordinateRing)
    (habA₀ : IsCoprime (traceFrobZ A₀) bA₀) (hcdA₀ : IsCoprime (traceFrobY A₀ * e₀) dA₀)
    (hm : ℕ) (hov : traceTransportOverlapMap A₀ bA₀ =
      algebraMap A₀.CoordinateRing (pdAffineIntersection A₀) e₀ ^ 3 *
        traceTransportOverlapMap A₀ (traceFrobZ A₀) ^ hm)
    (bA₂ : pdInfinityRing A₂) (e₂ dA₂ : A₂.CoordinateRing)
    (habA₂ : IsCoprime (traceFrobZ A₂) bA₂) (hcdA₂ : IsCoprime (traceFrobY A₂ * e₂) dA₂)
    (hm₂ : ℕ) (hov₂ : traceTransportOverlapMap A₂ bA₂ =
      algebraMap A₂.CoordinateRing (pdAffineIntersection A₂) e₂ ^ 3 *
        traceTransportOverlapMap A₂ (traceFrobZ A₂) ^ hm₂)
    (hb₂ : HEq ((traceCurveExtension A₀ k).infinity bA₀) ((traceCurveExtension A₂ k).infinity bA₂))
    (he₂a : HEq ((traceCurveExtension A₀ k).affine e₀) ((traceCurveExtension A₂ k).affine e₂))
    (ht₂a : HEq ((traceCurveExtension A₀ k).affine dA₀) ((traceCurveExtension A₂ k).affine dA₂))
    (m₀ : (A₀.map (algebraMap S F)).FunctionField ≃ₐ[F] L₀.toAffine.FunctionField)
    (u₁ : (A₀.map (algebraMap S F)).FunctionField →ₐ[F] (A₀.map (algebraMap S F)).FunctionField)
    (hx₀ : m₀ (traceGenericX (A₀.map (algebraMap S F))) = traceGenericX L₀.toAffine)
    (hy₀ : m₀ (traceGenericY (A₀.map (algebraMap S F))) = traceGenericY L₀.toAffine -
      algebraMap F L₀.toAffine.FunctionField (algebraMap U F c))
    (co₀ : p₀.comp m₀.toAlgHom = m₀.toAlgHom.comp u₁)
    (graphs₀ :
    letI : Algebra S L₀.toAffine.FunctionField :=
      ((algebraMap F L₀.toAffine.FunctionField).comp (algebraMap S F)).toAlgebra
    let x := traceGenericX L₀.toAffine
    let y := traceGenericY L₀.toAffine - algebraMap F L₀.toAffine.FunctionField (algebraMap U F c)
    ∃ (i : A₀.CoordinateRing →ₐ[S] L₀.toAffine.FunctionField)
      (k : pdInfinityRing A₀ →ₐ[S] L₀.toAffine.FunctionField)
      (j : pdAffineIntersection A₀ →ₐ[S] L₀.toAffine.FunctionField),
    (∀ a₀, j (algebraMap A₀.CoordinateRing (pdAffineIntersection A₀) a₀) = i a₀) ∧
    i (traceFrobX A₀) = x ∧ i (traceFrobY A₀) = y ∧
    k (traceFrobT A₀) = x/y ∧ k (traceFrobZ A₀) = y⁻¹ ∧
    TransportReferenceIntegral S x y (p₀ x) (p₀ y) (i dA₀) (i e₀) (k bA₀) hm)
    (m₂ : (A₂.map (algebraMap S F)).FunctionField ≃ₐ[F] L₂.toAffine.FunctionField)
    (u₁' : (A₂.map (algebraMap S F)).FunctionField →ₐ[F] (A₂.map (algebraMap S F)).FunctionField)
    (hx₂ : m₂ (traceGenericX (A₂.map (algebraMap S F))) = traceGenericX L₂.toAffine)
    (hy₂ : m₂ (traceGenericY (A₂.map (algebraMap S F))) = traceGenericY L₂.toAffine -
      algebraMap F L₂.toAffine.FunctionField (algebraMap U F c))
    (co₂ : p₂.comp m₂.toAlgHom = m₂.toAlgHom.comp u₁')
    (graphs₂ :
    letI : Algebra S L₂.toAffine.FunctionField :=
      ((algebraMap F L₂.toAffine.FunctionField).comp (algebraMap S F)).toAlgebra
    let x := traceGenericX L₂.toAffine
    let y := traceGenericY L₂.toAffine - algebraMap F L₂.toAffine.FunctionField (algebraMap U F c)
    ∃ (i : A₂.CoordinateRing →ₐ[S] L₂.toAffine.FunctionField)
      (k : pdInfinityRing A₂ →ₐ[S] L₂.toAffine.FunctionField)
      (j : pdAffineIntersection A₂ →ₐ[S] L₂.toAffine.FunctionField),
    (∀ a₂, j (algebraMap A₂.CoordinateRing (pdAffineIntersection A₂) a₂) = i a₂) ∧
    i (traceFrobX A₂) = x ∧ i (traceFrobY A₂) = y ∧
    k (traceFrobT A₂) = x/y ∧ k (traceFrobZ A₂) = y⁻¹ ∧
    TransportReferenceIntegral S x y (p₂ x) (p₂ y) (i dA₂) (i e₂) (k bA₂) hm₂)
    (finish :
      let D₁ := A₀.map (algebraMap S F)
      let D₁' := A₂.map (algebraMap S F)
        ∀ (Z : ∀ n : ℕ,
          let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
          {X : Matrix (Fin 2) (Fin 2) (traceTransportBall K ⧸ J) //
            TransportReferenceValue (traceTransportPadicPD p _) p (n+1)
              (W.map (Ideal.Quotient.mk J)) X}),
        ∀    {VT ST UT ZT : Type u} [CommRing VT] [CommRing ST]
      [CommRing UT] [CommRing ZT]
      [Algebra S VT] [Algebra S ST]
      [Algebra S UT] [Algebra S ZT]
      [Algebra A₀.CoordinateRing ST] [Algebra (pdInfinityRing A₀) ST] [Algebra VT ST] [Algebra (pdAffineIntersection A₀) ST] [Algebra (pdInfinityRing A₀) VT]
      [IsScalarTower S A₀.CoordinateRing ST] [IsScalarTower S (pdInfinityRing A₀) ST] [IsScalarTower S VT ST]
      [IsScalarTower S (pdAffineIntersection A₀) ST] [IsScalarTower S (pdInfinityRing A₀) VT]
      [IsScalarTower A₀.CoordinateRing (pdAffineIntersection A₀) ST] [IsScalarTower (pdInfinityRing A₀) (pdAffineIntersection A₀) ST] [IsScalarTower (pdInfinityRing A₀) VT ST]
      [Algebra VT ZT] [Algebra A₀.CoordinateRing ZT] [Algebra UT ZT] [Algebra ST ZT] [Algebra A₀.CoordinateRing UT]
      [IsScalarTower S VT ZT] [IsScalarTower S A₀.CoordinateRing ZT] [IsScalarTower S UT ZT]
      [IsScalarTower S ST ZT] [IsScalarTower S A₀.CoordinateRing UT]
      [IsScalarTower VT ST ZT] [IsScalarTower A₀.CoordinateRing ST ZT] [IsScalarTower A₀.CoordinateRing UT ZT]
  (aT bT : (pdInfinityRing A₀)) (cT dT : A₀.CoordinateRing)
      [IsLocalization.Away aT (pdAffineIntersection A₀)] [IsLocalization.Away bT VT]
      [IsLocalization.Away (aT*bT) ST] [IsLocalization.Away (algebraMap (pdInfinityRing A₀) VT aT) ST]
      [IsLocalization.Away cT ST] [IsLocalization.Away dT UT]
      [IsLocalization.Away (cT*dT) ZT] [IsLocalization.Away (algebraMap A₀.CoordinateRing UT cT) ZT]
    (habT : IsCoprime aT bT) (hcdT : IsCoprime cT dT)
    (fT : A₀.CoordinateRing →ₐ[S] UT) (gT : (pdInfinityRing A₀) →ₐ[S] VT) (hT : (pdAffineIntersection A₀) →ₐ[S] ZT)
    (hfT : ∀ x, hT (algebraMap A₀.CoordinateRing (pdAffineIntersection A₀) x) = algebraMap UT ZT (fT x))
    (hgT : ∀ y, hT (algebraMap (pdInfinityRing A₀) (pdAffineIntersection A₀) y) = algebraMap VT ZT (gT y))
          (j : UT →ₐ[S] D₁.toAffine.FunctionField),
          (∀ x, j (fT x) = u₁ (algebraMap D₁.toAffine.CoordinateRing D₁.toAffine.FunctionField ((traceCurveExtension A₀ F).affine x))) →
          (∀ x, j (algebraMap A₀.CoordinateRing UT x) = algebraMap D₁.toAffine.CoordinateRing D₁.toAffine.FunctionField ((traceCurveExtension A₀ F).affine x)) →
          let X₀ := transportLiftMatrix (traceTransportBasis A₀).equiv (traceTransportBasis A₀).equiv
            (transportDoublePull S A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀)
              VT ST UT ZT aT bT cT dT habT hcdT fT gT hT hfT hgT)
          (∀ᶠ m : ℕ in atTop, (∀ n : ℕ,
            let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
            let π := Ideal.Quotient.mk J
            letI : Algebra S (traceTransportBall K ⧸ J) := (π.comp (α.comp S.subtype)).toAlgebra
            TransportDoubleSource (traceTransportPadicPD p _) (n+1)
              (A₀.map (algebraMap S (traceTransportBall K ⧸ J))) (W.map π) p (r*m)
              (X₀.map (algebraMap S (traceTransportBall K ⧸ J))) (Z n).val)) →
        ∀    {VT' ST' UT' ZT' : Type u} [CommRing VT'] [CommRing ST']
      [CommRing UT'] [CommRing ZT']
      [Algebra S VT'] [Algebra S ST']
      [Algebra S UT'] [Algebra S ZT']
      [Algebra A₂.CoordinateRing ST'] [Algebra (pdInfinityRing A₂) ST'] [Algebra VT' ST'] [Algebra (pdAffineIntersection A₂) ST'] [Algebra (pdInfinityRing A₂) VT']
      [IsScalarTower S A₂.CoordinateRing ST'] [IsScalarTower S (pdInfinityRing A₂) ST'] [IsScalarTower S VT' ST']
      [IsScalarTower S (pdAffineIntersection A₂) ST'] [IsScalarTower S (pdInfinityRing A₂) VT']
      [IsScalarTower A₂.CoordinateRing (pdAffineIntersection A₂) ST'] [IsScalarTower (pdInfinityRing A₂) (pdAffineIntersection A₂) ST'] [IsScalarTower (pdInfinityRing A₂) VT' ST']
      [Algebra VT' ZT'] [Algebra A₂.CoordinateRing ZT'] [Algebra UT' ZT'] [Algebra ST' ZT'] [Algebra A₂.CoordinateRing UT']
      [IsScalarTower S VT' ZT'] [IsScalarTower S A₂.CoordinateRing ZT'] [IsScalarTower S UT' ZT']
      [IsScalarTower S ST' ZT'] [IsScalarTower S A₂.CoordinateRing UT']
      [IsScalarTower VT' ST' ZT'] [IsScalarTower A₂.CoordinateRing ST' ZT'] [IsScalarTower A₂.CoordinateRing UT' ZT']
  (aT' bT' : (pdInfinityRing A₂)) (cT' dT' : A₂.CoordinateRing)
      [IsLocalization.Away aT' (pdAffineIntersection A₂)] [IsLocalization.Away bT' VT']
      [IsLocalization.Away (aT'*bT') ST'] [IsLocalization.Away (algebraMap (pdInfinityRing A₂) VT' aT') ST']
      [IsLocalization.Away cT' ST'] [IsLocalization.Away dT' UT']
      [IsLocalization.Away (cT'*dT') ZT'] [IsLocalization.Away (algebraMap A₂.CoordinateRing UT' cT') ZT']
    (habT' : IsCoprime aT' bT') (hcdT' : IsCoprime cT' dT')
    (fT' : A₂.CoordinateRing →ₐ[S] UT') (gT' : (pdInfinityRing A₂) →ₐ[S] VT') (hT' : (pdAffineIntersection A₂) →ₐ[S] ZT')
    (hfT' : ∀ x, hT' (algebraMap A₂.CoordinateRing (pdAffineIntersection A₂) x) = algebraMap UT' ZT' (fT' x))
    (hgT' : ∀ y, hT' (algebraMap (pdInfinityRing A₂) (pdAffineIntersection A₂) y) = algebraMap VT' ZT' (gT' y))
          (j' : UT' →ₐ[S] D₁'.toAffine.FunctionField),
          (∀ x, j' (fT' x) = u₁' (algebraMap D₁'.toAffine.CoordinateRing D₁'.toAffine.FunctionField ((traceCurveExtension A₂ F).affine x))) →
          (∀ x, j' (algebraMap A₂.CoordinateRing UT' x) = algebraMap D₁'.toAffine.CoordinateRing D₁'.toAffine.FunctionField ((traceCurveExtension A₂ F).affine x)) →
          let X₀' := transportLiftMatrix (traceTransportBasis A₂).equiv (traceTransportBasis A₂).equiv
            (transportDoublePull S A₂.CoordinateRing (pdInfinityRing A₂) (pdAffineIntersection A₂)
              VT' ST' UT' ZT' aT' bT' cT' dT' habT' hcdT' fT' gT' hT' hfT' hgT')
          (∀ᶠ m : ℕ in atTop, (∀ n : ℕ,
            let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
            let π := Ideal.Quotient.mk J
            letI : Algebra S (traceTransportBall K ⧸ J) := (π.comp (α.comp S.subtype)).toAlgebra
            TransportDoubleSource (traceTransportPadicPD p _) (n+1)
              (A₂.map (algebraMap S (traceTransportBall K ⧸ J))) (W.map π) p (r*m)
              (X₀'.map (algebraMap S (traceTransportBall K ⧸ J))) (Z n).val)) →
          P) , P := by
  intro S _ _ W A₀ A₂ g₀' g₂' ha ha₂ eq bA₀ e₀ dA₀ habA₀ hcdA₀ hm hov
    bA₂ e₂ dA₂ habA₂ hcdA₂ hm₂ hov₂ hb₂ he₂a ht₂a
    m₀ u₁ hx₀ hy₀ co₀ graphs₀ m₂ u₁' hx₂ hy₂ co₂ graphs₂ finish
  letI : Algebra S k := (transportPreimageMap ((ResidueField.map α).comp (residue U)) k).toAlgebra
  letI : Algebra R k := γ.toAlgebra
  obtain ⟨hw,sur₀,ker₀,hρ⟩ := transport_unramified_start_data α k R γ ss kk red J₀ hf
  obtain ⟨i,t,hi,ht,htq,tower,eq₂,eqV⟩ :=
    transport_preimage_common (residue U) (ResidueField.map α) k sur D W₀ W₂ gd₀ gd₂ c q hc mem A₀ A₂ ha ha₂
  letI : Algebra k (ResidueField U) := i.toAlgebra
  letI := transport_preimage_fraction_prime F ((ResidueField.map α).comp (residue U)) k p
  letI : W.IsElliptic := hw.symm ▸ inferInstanceAs (J₀.map R.val.toRingHom).IsElliptic
  have et : algebraMap S F t = algebraMap U F c := congrArg (algebraMap U F) ht
  exact transport_reference_pair (F:=F) hq card (dvd_refl r) R.val.toRingHom sur₀ ker₀ J₀ _
    eq (α.comp S.subtype) hρ A₀ rfl sur bA₀ e₀ dA₀ habA₀ hcdA₀ hm hov W hw
    (α.comp S.subtype) hρ A₂ eq₂ sur bA₂ e₂ dA₂ habA₂ hcdA₂ hm₂ hov₂ hb₂ he₂a ht₂a
    U D A ψ rat ne n pull hp q eqV
    L₀ a₀ T₀ g₀ red₀ sr₀ spec₀ comm₀ atlas₀ p₀ hp₀ W₀ ge₀ gd₀ (fun _ => rfl)
    t htq tower m₀ u₁ hx₀ (by rw [et]; exact hy₀) co₀ (by rw [et]; exact graphs₀)
    L₂ a₂ T₂ g₂ red₂ sr₂ spec₂ comm₂ atlas₂ p₂ hp₂ W₂ ge₂ gd₂ (fun _ => rfl)
    t htq tower m₂ u₁' hx₂ (by rw [et]; exact hy₂) co₂ (by rw [et]; exact graphs₂) finish
#print axioms transport_reference_joint_descent
end Q484.Crystal
