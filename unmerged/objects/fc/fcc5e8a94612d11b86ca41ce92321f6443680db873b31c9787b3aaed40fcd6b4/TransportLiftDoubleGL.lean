import Q484.CrystalFull.TransportLiftDoubleActual
import Q484.CrystalFull.LiftShortActionsIntegral
namespace Q484.Crystal
open MvPowerSeries Filter IsLocalRing Q484.CrystalFull
universe u
variable {R K σ : Type u} [CommRing R] [IsDomain R] [CharZero R] [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] [Fintype σ]
    {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] [Algebra ℤ_[p] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries σ R)}) (MvPowerSeries σ R)]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 12000000

set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
theorem transport_lift_double_gl

    {F : Type u} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    [Algebra.IsAlgebraic ℚ F] (O : ValuationSubring F)
    [DecidableEq (ResidueField O)] [CharP (ResidueField O) p]
    [Algebra (ZMod p) (ResidueField O)]
    (single : ∀ (k : IntermediateField (ZMod p) (ResidueField O)), Finite k →
      ∀ (V : WeierstrassCurve k), V.IsElliptic →
      ∀ (T : Bool × Bool → MvPolynomial Bool k)
        (Y : WeierstrassCurve (ResidueField O)) [h : Y.IsElliptic]
        (a : AddMonoid.End Y.toAffine.Point),
        V.map (algebraMap k (ResidueField O)) = Y → a ≠ 0 →
        represents Y (MvPolynomial.map (algebraMap k (ResidueField O)) ∘ T) a →
        AtSomePlace (K := F) p V T)
    {I : Type*} [Finite I]
    (L₀ : IntermediateField ℚ F) [FiniteDimensional ℚ L₀]
    (Y : I → WeierstrassCurve (ResidueField O)) [∀ i, (Y i).IsElliptic]
    (β : ∀ i, AddMonoid.End (Y i).toAffine.Point)
    (rat : ∀ i, TraceRationalMap (β i))
    (ns : ∀ i (n : ℤ), β i ≠ (n : AddMonoid.End (Y i).toAffine.Point))
    (ι : F →+* K) (α : O →+* traceTransportBall K)
    (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))
    (A : WeierstrassCurve.Affine (MvPowerSeries σ R)) [A.IsElliptic]
    (hq : 1 < p^r) (hc : ∀ x : R, x^(p^r)-x ∈ Ideal.span {(p:R)})
    (hx : ¬ IsUnit (p:R))
    (hu : ¬ IsUnit (p:MvPowerSeries σ R)) (hv : ¬ IsUnit (p:traceTransportBall K))
    (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hp : 1 < (p:ℝ)) (hπ : ‖(p:K)‖ = 1/(p:ℝ)) :
    let W := A.map (traceIntegralConstant f hf)
    let E := fun t : {x : σ → K // ∀ i, ‖x i‖ < 1} => A.map (traceIntegralEval f hf t.val t.property)
    let M := fun i : σ => (traceCompleteConnection A hu
      ((pderiv i : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)).restrictScalars ℤ_[p])).map
        (MvPowerSeries.map f)
    ∃ P B : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K),
      P.map constantCoeff = 1 ∧ B.map constantCoeff = 1 ∧ P * B = 1 ∧ B * P = 1 ∧
      (∀ i, P.map (pderiv i) = M i * P) ∧ (∀ i, B.map (pderiv i) = -(B * M i)) ∧
      (∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 (((p^r:ℕ) : ℝ) * d.degree) ∧
        ‖coeff d (B i j)‖ ≤ max 1 (((p^r:ℕ) : ℝ) * d.degree)) ∧
      ∃ k : TraceFrobRelated p r W W, ∃ U : Matrix (Fin 2) (Fin 2) K,
      U * (k.matrix hv).map (traceTransportBall K).subtype = 1 ∧
      (k.matrix hv).map (traceTransportBall K).subtype * U = 1 ∧
      ∃ H : IntermediateField ℚ F, FiniteDimensional ℚ H ∧ L₀ ≤ H ∧
      ∃ N : IntermediateField ℚ F, FiniteDimensional ℚ N ∧ H ≤ N ∧ ∀ i i' : I,
    ∃ (V : WeierstrassCurve (integralPart O.toSubring H))
      (pol : Bool × Bool → MvPolynomial Bool (integralPart O.toSubring H))
      (hV : V.IsElliptic),
      letI := hV
      let j := (integralPart O.toSubring H).subtype
      let A₀ : WeierstrassCurve.Affine O := V.map j
      let D : WeierstrassCurve F := A₀.map (algebraMap O F)
      ∃ (Y₀ : WeierstrassCurve (ResidueField O)) (hD : Y₀.IsElliptic),
      letI := hD
      ∃ (a : AddMonoid.End D.toAffine.Point)
        (red : D.toAffine.Point →+ Y₀.toAffine.Point) (mark : Y₀.toAffine.Point ≃+ (Y i).toAffine.Point)
        (Q : (Matrix (Fin 2) (Fin 2) N)ˣ),
        A₀.map (residue O) = Y₀ ∧
        represents D (MvPolynomial.map (O.toSubring.subtype.comp j) ∘ pol) a ∧
        (∀ n : ℤ, ∃ x, a x ≠ n • x) ∧ Function.Surjective red ∧
        TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) D Y₀ red ∧
        linear_marking_over O H mark ∧ linear_marking_over O H mark.symm ∧
        (∃ v : WeierstrassCurve.VariableChange (integralPart O.toSubring H),
          v.map ((residue O).comp j) • Y₀ = Y i ∧
          (∀ x : Y₀.toAffine.Point, x ≠ 0 →
            affineCoords (Y i).toAffine (mark x) false = traceChangeX (v.map ((residue O).comp j)) (affineCoords Y₀.toAffine x false) ∧
            affineCoords (Y i).toAffine (mark x) true = traceChangeY (v.map ((residue O).comp j))
              (affineCoords Y₀.toAffine x false) (affineCoords Y₀.toAffine x true)) ∧
          ∀ c d : F, 12*c = D.b₂ → 12*d = (v.map (O.toSubring.subtype.comp j) • D).b₂ →
            traceGauge (-d) * transportVariableMatrix D (v.map (O.toSubring.subtype.comp j)) * traceGauge c =
            !![(O.toSubring.subtype.comp j) v.u,0;0,(O.toSubring.subtype.comp j) (↑v.u⁻¹)]) ∧
        LiftShortAction D a (Q.val.map N.val) ∧
        (∀ m : ℕ, ∀ x, mark (red ((a ^ m) x)) = (β i ^ m) (mark (red x))) ∧
    ∃ (V' : WeierstrassCurve (integralPart O.toSubring H))
      (pol' : Bool × Bool → MvPolynomial Bool (integralPart O.toSubring H))
      (hV' : V'.IsElliptic),
      letI := hV'
      let j' := (integralPart O.toSubring H).subtype
      let A₀' : WeierstrassCurve.Affine O := V'.map j'
      let D' : WeierstrassCurve F := A₀'.map (algebraMap O F)
      ∃ (Y₀' : WeierstrassCurve (ResidueField O)) (hD' : Y₀'.IsElliptic),
      letI := hD'
      ∃ (a' : AddMonoid.End D'.toAffine.Point)
        (red' : D'.toAffine.Point →+ Y₀'.toAffine.Point) (mark' : Y₀'.toAffine.Point ≃+ (Y i').toAffine.Point)
        (Q' : (Matrix (Fin 2) (Fin 2) N)ˣ),
        A₀'.map (residue O) = Y₀' ∧
        represents D' (MvPolynomial.map (O.toSubring.subtype.comp j') ∘ pol') a' ∧
        (∀ n : ℤ, ∃ x, a' x ≠ n • x) ∧ Function.Surjective red' ∧
        TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) D' Y₀' red' ∧
        linear_marking_over O H mark' ∧ linear_marking_over O H mark'.symm ∧
        (∃ v : WeierstrassCurve.VariableChange (integralPart O.toSubring H),
          v.map ((residue O).comp j') • Y₀' = Y i' ∧
          (∀ x : Y₀'.toAffine.Point, x ≠ 0 →
            affineCoords (Y i').toAffine (mark' x) false = traceChangeX (v.map ((residue O).comp j')) (affineCoords Y₀'.toAffine x false) ∧
            affineCoords (Y i').toAffine (mark' x) true = traceChangeY (v.map ((residue O).comp j'))
              (affineCoords Y₀'.toAffine x false) (affineCoords Y₀'.toAffine x true)) ∧
          ∀ c d : F, 12*c = D'.b₂ → 12*d = (v.map (O.toSubring.subtype.comp j') • D').b₂ →
            traceGauge (-d) * transportVariableMatrix D' (v.map (O.toSubring.subtype.comp j')) * traceGauge c =
            !![(O.toSubring.subtype.comp j') v.u,0;0,(O.toSubring.subtype.comp j') (↑v.u⁻¹)]) ∧
        LiftShortAction D' a' (Q'.val.map N.val) ∧
        (∀ m : ℕ, ∀ x, mark' (red' ((a' ^ m) x)) = (β i' ^ m) (mark' (red' x))) ∧
      ∀ s t : {x : σ → K // ∀ i, ‖x i‖ < 1},
      let L := traceGauge (transportShortEntry (E t)) * P.map (traceTransportValue t.val) *
        B.map (traceTransportValue s.val) * traceGauge (-transportShortEntry (E s))
      let C := traceGauge (transportShortEntry (E s)) * P.map (traceTransportValue s.val) *
        B.map (traceTransportValue t.val) * traceGauge (-transportShortEntry (E t))
      L * C = 1 ∧ C * L = 1 ∧ C = L⁻¹ ∧ C.det = 1 ∧


      (A₀.map α = E s → A₀'.map α = E t →
        ∃ (_ : DecidableEq D.toAffine.FunctionField) (atlas : TraceAtlas D.toAffine)
          (u : D.toAffine.FunctionField →ₐ[F] D.toAffine.FunctionField)
          (G : Module.End F (transportH1 D)), tracePullEval atlas a u ∧ transportCohomRealizes D D u G ∧
        ∃ (_ : DecidableEq D'.toAffine.FunctionField) (atlas' : TraceAtlas D'.toAffine)
          (u' : D'.toAffine.FunctionField →ₐ[F] D'.toAffine.FunctionField)
          (G' : Module.End F (transportH1 D')), tracePullEval atlas' a' u' ∧ transportCohomRealizes D' D' u' G' ∧
        ∀ (Z : ∀ n : ℕ,
          let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
          {T : Matrix (Fin 2) (Fin 2) (traceTransportBall K ⧸ J) //
            TransportReferenceValue (traceTransportPadicPD p _) p (n+1)
              (W.map (Ideal.Quotient.mk J)) T}),
        ∀    {VA₀ SA₀ UA₀ ZA₀ : Type u} [CommRing VA₀] [CommRing SA₀]
      [CommRing UA₀] [CommRing ZA₀]
      [Algebra (↥O) VA₀] [Algebra (↥O) SA₀]
      [Algebra (↥O) UA₀] [Algebra (↥O) ZA₀]
      [Algebra A₀.CoordinateRing SA₀] [Algebra (pdInfinityRing A₀) SA₀] [Algebra VA₀ SA₀] [Algebra (pdAffineIntersection A₀) SA₀] [Algebra (pdInfinityRing A₀) VA₀]
      [IsScalarTower (↥O) A₀.CoordinateRing SA₀] [IsScalarTower (↥O) (pdInfinityRing A₀) SA₀] [IsScalarTower (↥O) VA₀ SA₀]
      [IsScalarTower (↥O) (pdAffineIntersection A₀) SA₀] [IsScalarTower (↥O) (pdInfinityRing A₀) VA₀]
      [IsScalarTower A₀.CoordinateRing (pdAffineIntersection A₀) SA₀] [IsScalarTower (pdInfinityRing A₀) (pdAffineIntersection A₀) SA₀] [IsScalarTower (pdInfinityRing A₀) VA₀ SA₀]
      [Algebra VA₀ ZA₀] [Algebra A₀.CoordinateRing ZA₀] [Algebra UA₀ ZA₀] [Algebra SA₀ ZA₀] [Algebra A₀.CoordinateRing UA₀]
      [IsScalarTower (↥O) VA₀ ZA₀] [IsScalarTower (↥O) A₀.CoordinateRing ZA₀] [IsScalarTower (↥O) UA₀ ZA₀]
      [IsScalarTower (↥O) SA₀ ZA₀] [IsScalarTower (↥O) A₀.CoordinateRing UA₀]
      [IsScalarTower VA₀ SA₀ ZA₀] [IsScalarTower A₀.CoordinateRing SA₀ ZA₀] [IsScalarTower A₀.CoordinateRing UA₀ ZA₀]
  (aA₀ bA₀ : (pdInfinityRing A₀)) (cA₀ dA₀ : A₀.CoordinateRing)
      [IsLocalization.Away aA₀ (pdAffineIntersection A₀)] [IsLocalization.Away bA₀ VA₀]
      [IsLocalization.Away (aA₀*bA₀) SA₀] [IsLocalization.Away (algebraMap (pdInfinityRing A₀) VA₀ aA₀) SA₀]
      [IsLocalization.Away cA₀ SA₀] [IsLocalization.Away dA₀ UA₀]
      [IsLocalization.Away (cA₀*dA₀) ZA₀] [IsLocalization.Away (algebraMap A₀.CoordinateRing UA₀ cA₀) ZA₀]
    (habA₀ : IsCoprime aA₀ bA₀) (hcdA₀ : IsCoprime cA₀ dA₀)
    (fA₀ : A₀.CoordinateRing →ₐ[(↥O)] UA₀) (gA₀ : (pdInfinityRing A₀) →ₐ[(↥O)] VA₀) (hA₀ : (pdAffineIntersection A₀) →ₐ[(↥O)] ZA₀)
    (hfA₀ : ∀ x, hA₀ (algebraMap A₀.CoordinateRing (pdAffineIntersection A₀) x) = algebraMap UA₀ ZA₀ (fA₀ x))
    (hgA₀ : ∀ y, hA₀ (algebraMap (pdInfinityRing A₀) (pdAffineIntersection A₀) y) = algebraMap VA₀ ZA₀ (gA₀ y))
          (j : UA₀ →ₐ[(↥O)] D.toAffine.FunctionField),
          (∀ x, j (fA₀ x) = u (algebraMap D.toAffine.CoordinateRing D.toAffine.FunctionField ((traceCurveExtension A₀ F).affine x))) →
          (∀ x, j (algebraMap A₀.CoordinateRing UA₀ x) = algebraMap D.toAffine.CoordinateRing D.toAffine.FunctionField ((traceCurveExtension A₀ F).affine x)) →
          let X₀ := transportLiftMatrix (traceTransportBasis A₀).equiv (traceTransportBasis A₀).equiv
            (transportDoublePull (↥O) A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀)
              VA₀ SA₀ UA₀ ZA₀ aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀)
          (∀ᶠ m : ℕ in atTop, (∀ n : ℕ,
            let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
            let π := Ideal.Quotient.mk J
            letI : Algebra (↥O) (traceTransportBall K ⧸ J) := (π.comp α).toAlgebra
            TransportDoubleSource (traceTransportPadicPD p _) (n+1)
              (A₀.map (algebraMap (↥O) (traceTransportBall K ⧸ J))) (W.map π) p (r*m)
              (X₀.map (algebraMap (↥O) (traceTransportBall K ⧸ J))) (Z n).val)) →
        ∀    {VA₀' SA₀' UA₀' ZA₀' : Type u} [CommRing VA₀'] [CommRing SA₀']
      [CommRing UA₀'] [CommRing ZA₀']
      [Algebra (↥O) VA₀'] [Algebra (↥O) SA₀']
      [Algebra (↥O) UA₀'] [Algebra (↥O) ZA₀']
      [Algebra A₀'.CoordinateRing SA₀'] [Algebra (pdInfinityRing A₀') SA₀'] [Algebra VA₀' SA₀'] [Algebra (pdAffineIntersection A₀') SA₀'] [Algebra (pdInfinityRing A₀') VA₀']
      [IsScalarTower (↥O) A₀'.CoordinateRing SA₀'] [IsScalarTower (↥O) (pdInfinityRing A₀') SA₀'] [IsScalarTower (↥O) VA₀' SA₀']
      [IsScalarTower (↥O) (pdAffineIntersection A₀') SA₀'] [IsScalarTower (↥O) (pdInfinityRing A₀') VA₀']
      [IsScalarTower A₀'.CoordinateRing (pdAffineIntersection A₀') SA₀'] [IsScalarTower (pdInfinityRing A₀') (pdAffineIntersection A₀') SA₀'] [IsScalarTower (pdInfinityRing A₀') VA₀' SA₀']
      [Algebra VA₀' ZA₀'] [Algebra A₀'.CoordinateRing ZA₀'] [Algebra UA₀' ZA₀'] [Algebra SA₀' ZA₀'] [Algebra A₀'.CoordinateRing UA₀']
      [IsScalarTower (↥O) VA₀' ZA₀'] [IsScalarTower (↥O) A₀'.CoordinateRing ZA₀'] [IsScalarTower (↥O) UA₀' ZA₀']
      [IsScalarTower (↥O) SA₀' ZA₀'] [IsScalarTower (↥O) A₀'.CoordinateRing UA₀']
      [IsScalarTower VA₀' SA₀' ZA₀'] [IsScalarTower A₀'.CoordinateRing SA₀' ZA₀'] [IsScalarTower A₀'.CoordinateRing UA₀' ZA₀']
  (aA₀' bA₀' : (pdInfinityRing A₀')) (cA₀' dA₀' : A₀'.CoordinateRing)
      [IsLocalization.Away aA₀' (pdAffineIntersection A₀')] [IsLocalization.Away bA₀' VA₀']
      [IsLocalization.Away (aA₀'*bA₀') SA₀'] [IsLocalization.Away (algebraMap (pdInfinityRing A₀') VA₀' aA₀') SA₀']
      [IsLocalization.Away cA₀' SA₀'] [IsLocalization.Away dA₀' UA₀']
      [IsLocalization.Away (cA₀'*dA₀') ZA₀'] [IsLocalization.Away (algebraMap A₀'.CoordinateRing UA₀' cA₀') ZA₀']
    (habA₀' : IsCoprime aA₀' bA₀') (hcdA₀' : IsCoprime cA₀' dA₀')
    (fA₀' : A₀'.CoordinateRing →ₐ[(↥O)] UA₀') (gA₀' : (pdInfinityRing A₀') →ₐ[(↥O)] VA₀') (hA₀' : (pdAffineIntersection A₀') →ₐ[(↥O)] ZA₀')
    (hfA₀' : ∀ x, hA₀' (algebraMap A₀'.CoordinateRing (pdAffineIntersection A₀') x) = algebraMap UA₀' ZA₀' (fA₀' x))
    (hgA₀' : ∀ y, hA₀' (algebraMap (pdInfinityRing A₀') (pdAffineIntersection A₀') y) = algebraMap VA₀' ZA₀' (gA₀' y))
          (j' : UA₀' →ₐ[(↥O)] D'.toAffine.FunctionField),
          (∀ x, j' (fA₀' x) = u' (algebraMap D'.toAffine.CoordinateRing D'.toAffine.FunctionField ((traceCurveExtension A₀' F).affine x))) →
          (∀ x, j' (algebraMap A₀'.CoordinateRing UA₀' x) = algebraMap D'.toAffine.CoordinateRing D'.toAffine.FunctionField ((traceCurveExtension A₀' F).affine x)) →
          let X₀' := transportLiftMatrix (traceTransportBasis A₀').equiv (traceTransportBasis A₀').equiv
            (transportDoublePull (↥O) A₀'.CoordinateRing (pdInfinityRing A₀') (pdAffineIntersection A₀')
              VA₀' SA₀' UA₀' ZA₀' aA₀' bA₀' cA₀' dA₀' habA₀' hcdA₀' fA₀' gA₀' hA₀' hfA₀' hgA₀')
          (∀ᶠ m : ℕ in atTop, (∀ n : ℕ,
            let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
            let π := Ideal.Quotient.mk J
            letI : Algebra (↥O) (traceTransportBall K ⧸ J) := (π.comp α).toAlgebra
            TransportDoubleSource (traceTransportPadicPD p _) (n+1)
              (A₀'.map (algebraMap (↥O) (traceTransportBall K ⧸ J))) (W.map π) p (r*m)
              (X₀'.map (algebraMap (↥O) (traceTransportBall K ⧸ J))) (Z n).val)) →
          C⁻¹ * (Q.val.map N.val).map ι * C = (Q'.val.map N.val).map ι) := by
  intro W E M
  obtain ⟨P,B,p0,b0,pb,bp,dp,db,bnd,k,U,inv,right,ev⟩ :=
    transport_lift_double_actual A hq hc hx hu hv f hf inj hp hπ
  obtain ⟨H,hH,inc,N,hN,le,g⟩ := simultaneous_short_actions_integral O p single L₀ Y β rat ns
  refine ⟨P,B,p0,b0,pb,bp,dp,db,bnd,k,U,inv,right,H,hH,inc,N,hN,le,?_⟩
  intro i i'
  obtain ⟨V,pol,hV,Y₀,hD,a,red,mark,Q,hd,ha,hns,hs,hr,hf₀,hi,chg,hQ,comm⟩ := g i
  refine ⟨V,pol,hV,Y₀,hD,a,red,mark,Q,hd,ha,hns,hs,hr,hf₀,hi,chg,hQ,comm,?_⟩
  obtain ⟨V',pol',hV',Y₀',hD',a',red',mark',Q',hd',ha',hns',hs',hr',hf₀',hi',chg',hQ',comm'⟩ := g i'
  refine ⟨V',pol',hV',Y₀',hD',a',red',mark',Q',hd',ha',hns',hs',hr',hf₀',hi',chg',hQ',comm',?_⟩
  intro s t L C
  obtain ⟨lc,cl,ci,cd,eq⟩ := ev s t
  refine ⟨lc,cl,ci,cd,?_⟩
  intro has hat
  obtain ⟨inst,atlas,u,G,hg,hG,nextSide⟩ := eq ι α _ has hvα a _ hQ
  exact ⟨inst,atlas,u,G,hg,hG,nextSide ι α _ hat hvα a' _ hQ'⟩
#print axioms transport_lift_double_gl
end Q484.Crystal
