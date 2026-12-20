import Q484.Crystal.ExceptionDeuringMapsN6
import Q484.Crystal.ExceptionDeuringJointOpensN7
namespace Q484.Crystal.NeroFirstCopy
open IsLocalRing Q484.CrystalFull WeierstrassCurve
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

def firstDeuringDenUseN7
    {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F) (ι : F →+* K) (α : O →+* traceTransportBall K)
    {M : IntermediateField ℚ F} (Q d : (Matrix (Fin 2) (Fin 2) M)ˣ)
    (A₀ : WeierstrassCurve.Affine O) [A₀.IsElliptic] :
    let D : WeierstrassCurve F := A₀.map (algebraMap O F)
    (D.toAffine.FunctionField →ₐ[F] D.toAffine.FunctionField) → Prop :=
  let E := A₀.map α
  let D : WeierstrassCurve F := A₀.map (algebraMap O F)
  fun u =>
        ∀ {n : ℕ} {d₁ e₁ b₁ : D.toAffine.FunctionField},
        TransportReferenceIntegral ↥O (traceGenericX D.toAffine) (traceGenericY D.toAffine)
          (u (traceGenericX D.toAffine)) (u (traceGenericY D.toAffine)) d₁ e₁ b₁ n →
        ∃ (B : pdInfinityRing A₀) (e₀ d₀ : A₀.CoordinateRing)
          (i : A₀.CoordinateRing →ₐ[↥O] D.toAffine.FunctionField)
          (g : pdInfinityRing A₀ →ₐ[↥O] D.toAffine.FunctionField),
        g B = b₁ ∧ i e₀ = e₁ ∧ i d₀ = d₁ ∧
        i (traceFrobX A₀) = traceGenericX D.toAffine ∧ i (traceFrobY A₀) = traceGenericY D.toAffine ∧
        g (traceFrobT A₀) = traceGenericX D.toAffine / traceGenericY D.toAffine ∧
        g (traceFrobZ A₀) = (traceGenericY D.toAffine)⁻¹ ∧
        IsCoprime (traceFrobZ A₀) B ∧ IsCoprime (traceFrobY A₀ * e₀) d₀ ∧
        traceTransportOverlapMap A₀ B =
          (algebraMap A₀.CoordinateRing (pdAffineIntersection A₀) e₀)^3 *
            traceTransportOverlapMap A₀ (traceFrobZ A₀)^n ∧
        ∀ (hab : IsCoprime (traceFrobZ A₀) B) (hcd : IsCoprime (traceFrobY A₀ * e₀) d₀) (result : Prop), (∀
   {VA₀ SA₀ UA₀ ZA₀ : Type} [CommRing VA₀] [CommRing SA₀]
      [CommRing UA₀] [CommRing ZA₀]
      [Algebra ↥O VA₀] [Algebra ↥O SA₀]
      [Algebra ↥O UA₀] [Algebra ↥O ZA₀]
      [Algebra A₀.CoordinateRing SA₀] [Algebra (pdInfinityRing A₀) SA₀] [Algebra VA₀ SA₀] [Algebra (pdAffineIntersection A₀) SA₀] [Algebra (pdInfinityRing A₀) VA₀]
      [IsScalarTower ↥O A₀.CoordinateRing SA₀] [IsScalarTower ↥O (pdInfinityRing A₀) SA₀] [IsScalarTower ↥O VA₀ SA₀]
      [IsScalarTower ↥O (pdAffineIntersection A₀) SA₀] [IsScalarTower ↥O (pdInfinityRing A₀) VA₀]
      [IsScalarTower A₀.CoordinateRing (pdAffineIntersection A₀) SA₀] [IsScalarTower (pdInfinityRing A₀) (pdAffineIntersection A₀) SA₀] [IsScalarTower (pdInfinityRing A₀) VA₀ SA₀]
      [Algebra VA₀ ZA₀] [Algebra A₀.CoordinateRing ZA₀] [Algebra UA₀ ZA₀] [Algebra SA₀ ZA₀] [Algebra A₀.CoordinateRing UA₀]
      [IsScalarTower ↥O VA₀ ZA₀] [IsScalarTower ↥O A₀.CoordinateRing ZA₀] [IsScalarTower ↥O UA₀ ZA₀]
      [IsScalarTower ↥O SA₀ ZA₀] [IsScalarTower ↥O A₀.CoordinateRing UA₀]
      [IsScalarTower VA₀ SA₀ ZA₀] [IsScalarTower A₀.CoordinateRing SA₀ ZA₀] [IsScalarTower A₀.CoordinateRing UA₀ ZA₀]

      [IsLocalization.Away (traceFrobZ A₀) (pdAffineIntersection A₀)] [IsLocalization.Away B VA₀]
      [IsLocalization.Away ((traceFrobZ A₀)*B) SA₀] [IsLocalization.Away (algebraMap (pdInfinityRing A₀) VA₀ (traceFrobZ A₀)) SA₀]
      [IsLocalization.Away (traceFrobY A₀ * e₀) SA₀] [IsLocalization.Away d₀ UA₀]
      [IsLocalization.Away ((traceFrobY A₀ * e₀)*d₀) ZA₀] [IsLocalization.Away (algebraMap A₀.CoordinateRing UA₀ (traceFrobY A₀ * e₀)) ZA₀]

    (fA₀ : A₀.CoordinateRing →ₐ[↥O] UA₀) (gA₀ : (pdInfinityRing A₀) →ₐ[↥O] VA₀) (hA₀ : (pdAffineIntersection A₀) →ₐ[↥O] ZA₀)
    (hfA₀ : ∀ x, hA₀ (algebraMap A₀.CoordinateRing (pdAffineIntersection A₀) x) = algebraMap UA₀ ZA₀ (fA₀ x))
    (hgA₀ : ∀ y, hA₀ (algebraMap (pdInfinityRing A₀) (pdAffineIntersection A₀) y) = algebraMap VA₀ ZA₀ (gA₀ y))
          (j : UA₀ →ₐ[↥O] D.toAffine.FunctionField), Function.Injective j →
          (∀ x, j (fA₀ x) = u (algebraMap D.toAffine.CoordinateRing D.toAffine.FunctionField ((traceCurveExtension A₀ F).affine x))) →
          (∀ x, j (algebraMap A₀.CoordinateRing UA₀ x) = algebraMap D.toAffine.CoordinateRing D.toAffine.FunctionField ((traceCurveExtension A₀ F).affine x)) →
          let X₀ := transportLiftMatrix (traceTransportBasis A₀).equiv (traceTransportBasis A₀).equiv
            (transportDoublePull ↥O A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀)
              VA₀ SA₀ UA₀ ZA₀ (traceFrobZ A₀) B (traceFrobY A₀ * e₀) d₀ hab hcd fA₀ gA₀ hA₀ hfA₀ hgA₀)
          traceGauge (transportShortEntry E) * (X₀.map α).map (traceTransportBall K).subtype *
            traceGauge (-transportShortEntry E) = ((d * Q * d⁻¹).val.map M.val).map ι → result) → result

theorem firstDeuringDenReadN7
    {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F) [DecidableEq (ResidueField O)]
    (ι : F →+* K) (α : O →+* traceTransportBall K)
    (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))
    {Y : WeierstrassCurve (ResidueField O)} [Y.IsElliptic]
    {ψ : AddMonoid.End Y.toAffine.Point}
    {L M : IntermediateField ℚ F}
    {V : WeierstrassCurve (integralPart O.toSubring L)}
    {v : VariableChange (integralPart O.toSubring L)}
    {Q d : (Matrix (Fin 2) (Fin 2) M)ˣ}
    (left : TransportIntegralLine O L M Y ψ V v Q d) :
    let t := (integralPart O.toSubring L).subtype
    let A₀ : WeierstrassCurve.Affine O := v.map t • V.map t
    let E := A₀.map α
    let D : WeierstrassCurve F := A₀.map (algebraMap O F)
    ∃ good : A₀.IsElliptic, letI := good
    ∃ (b : AddMonoid.End D.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool F)
      (red : D.toAffine.Point →+ Y.toAffine.Point),
      represents D T b ∧ Function.Surjective red ∧
      TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) D Y red ∧
      (∀ x, red (b x) = ψ (red x)) ∧
      ∃ (_ : DecidableEq D.toAffine.FunctionField) (atlas : TraceAtlas D.toAffine)
          (u : D.toAffine.FunctionField →ₐ[F] D.toAffine.FunctionField)
          (G : Module.End F (transportH1 D)), tracePullEval atlas b u ∧ transportCohomRealizes D D u G ∧
        firstDeuringDenUseN7 O ι α Q d A₀ u := by
  intro t A₀ E D
  refine Exists.imp (fun good => ?_) (firstDeuringMapsN6 O ι α hvα left)
  intro data
  refine Exists.imp (fun b => ?_) data
  intro h
  refine Exists.imp (fun T => ?_) h
  intro hT
  refine Exists.imp (fun red => ?_) hT
  rintro ⟨rep,sr,sp,comm,inst,atlas,u,G,hg,hG,read⟩
  refine ⟨rep,sr,sp,comm,inst,atlas,u,G,hg,hG,?_⟩
  letI := good
  unfold firstDeuringDenUseN7
  dsimp only
  intro n d₁ e₁ b₁ given
  have hy : traceGenericY D.toAffine ≠ 0 := by
    intro h
    have oy := atlas.oy
    rw [h,map_zero,HahnSeries.order_zero] at oy
    norm_num at oy
  obtain ⟨i,g,f,_,_,_,ia,_,hx,hy',ht,hz,_,_,B,e₀,d₀,hB,he,hd,cp,cd,ov⟩ :=
    firstDeuringDenominatorsN7 (K:=F) A₀ hy given
  refine ⟨B,e₀,d₀,i,g,hB,he,hd,hx,hy',ht,hz,cp,cd,ov,?_⟩
  have eq : TransportReferenceIntegral ↥O (traceGenericX D.toAffine) (traceGenericY D.toAffine)
      (u (traceGenericX D.toAffine)) (u (traceGenericY D.toAffine)) (i d₀) (i e₀) (g B) n := by
    rw [hd,he,hB]; exact given
  intro hab hcd result use
  exact read hy (n:=n) B e₀ d₀ i g f ia hx hy' ht hz eq hab hcd result use
#print axioms firstDeuringDenReadN7
end Q484.Crystal.NeroFirstCopy


