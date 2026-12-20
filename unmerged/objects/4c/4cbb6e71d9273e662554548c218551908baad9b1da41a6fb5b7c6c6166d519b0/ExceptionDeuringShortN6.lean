import Q484.CrystalFull.TransportIntegralLines
import Q484.CrystalFull.TransportSourceActual
namespace Q484.Crystal.NeroFirstCopy
open IsLocalRing Q484.CrystalFull WeierstrassCurve
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem firstDeuringShortN6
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
        ∀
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
  (aA₀ bA₀ : (pdInfinityRing A₀)) (cA₀ dA₀ : A₀.CoordinateRing)
      [IsLocalization.Away aA₀ (pdAffineIntersection A₀)] [IsLocalization.Away bA₀ VA₀]
      [IsLocalization.Away (aA₀*bA₀) SA₀] [IsLocalization.Away (algebraMap (pdInfinityRing A₀) VA₀ aA₀) SA₀]
      [IsLocalization.Away cA₀ SA₀] [IsLocalization.Away dA₀ UA₀]
      [IsLocalization.Away (cA₀*dA₀) ZA₀] [IsLocalization.Away (algebraMap A₀.CoordinateRing UA₀ cA₀) ZA₀]
    (habA₀ : IsCoprime aA₀ bA₀) (hcdA₀ : IsCoprime cA₀ dA₀)
    (fA₀ : A₀.CoordinateRing →ₐ[↥O] UA₀) (gA₀ : (pdInfinityRing A₀) →ₐ[↥O] VA₀) (hA₀ : (pdAffineIntersection A₀) →ₐ[↥O] ZA₀)
    (hfA₀ : ∀ x, hA₀ (algebraMap A₀.CoordinateRing (pdAffineIntersection A₀) x) = algebraMap UA₀ ZA₀ (fA₀ x))
    (hgA₀ : ∀ y, hA₀ (algebraMap (pdInfinityRing A₀) (pdAffineIntersection A₀) y) = algebraMap VA₀ ZA₀ (gA₀ y))
          (j : UA₀ →ₐ[↥O] D.toAffine.FunctionField),
          (∀ x, j (fA₀ x) = u (algebraMap D.toAffine.CoordinateRing D.toAffine.FunctionField ((traceCurveExtension A₀ F).affine x))) →
          (∀ x, j (algebraMap A₀.CoordinateRing UA₀ x) = algebraMap D.toAffine.CoordinateRing D.toAffine.FunctionField ((traceCurveExtension A₀ F).affine x)) →
          let X₀ := transportLiftMatrix (traceTransportBasis A₀).equiv (traceTransportBasis A₀).equiv
            (transportDoublePull ↥O A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀)
              VA₀ SA₀ UA₀ ZA₀ aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀)
          traceGauge (transportShortEntry E) * (X₀.map α).map (traceTransportBall K).subtype *
            traceGauge (-transportShortEntry E) = ((d * Q * d⁻¹).val.map M.val).map ι := by
  intro t A₀ E D
  obtain ⟨good,D₀,hd,a,U,r,f,e,hv,hf,rep,_,act,sur,spec,powers,dd,di⟩ := left
  letI := good
  letI := hd
  letI : A₀.IsElliptic := by unfold A₀; infer_instance
  obtain ⟨_,b,T,P,red,hT,hP,hm,sr,sp,comm,_⟩ :=
    transport_original_marked O (V.map t) (v.map t) D₀ Y e hv f hf ψ a _ rep _ act r sur spec powers
  have pe : P = (d * Q * d⁻¹).val.map M.val := by
    rw [← dd] at hm
    rw [Units.val_mul,Units.val_mul,Matrix.map_mul,Matrix.map_mul]
    rw [← hm,Matrix.mul_assoc,← Matrix.map_mul,Units.mul_inv,Matrix.map_one _ (map_zero _) (map_one _),mul_one]
  have hb : ι D.b₂ = (E.a₁:K)^2 + 4*(E.a₂:K) := by
    have h1 := DFunLike.congr_fun hvα A₀.a₁
    have h2 := DFunLike.congr_fun hvα A₀.a₂
    change (α A₀.a₁ : K) = ι (algebraMap O F A₀.a₁) at h1
    change (α A₀.a₂ : K) = ι (algebraMap O F A₀.a₂) at h2
    change ι ((algebraMap O F A₀.a₁)^2 + 4 * algebraMap O F A₀.a₂) =
      (α A₀.a₁ : K)^2 + 4 * (α A₀.a₂ : K)
    rw [map_add,map_pow,map_mul,map_ofNat,h1,h2]
  obtain ⟨inst,atlas,u,G,hg,hG,hmap⟩ := lift_short_generic_map D b hP ι E hb
  refine ⟨inferInstance,b,T,red,hT,sr,sp,comm,inst,atlas,u,G,hg,hG,?_⟩
  intro VA₀ SA₀ UA₀ ZA₀
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ aA₀ bA₀ cA₀ dA₀ _ _ _ _ _ _ _ _ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀ j hjf hj X₀
  have hball := transport_double_ball (S:=SA₀) A₀ aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀ j u hjf hj G hG ι α hvα
  rw [← pe,hmap]
  exact congrArg (fun T => traceGauge (transportShortEntry E) * T *
      traceGauge (-transportShortEntry E)) hball
#print axioms firstDeuringShortN6
end Q484.Crystal.NeroFirstCopy
