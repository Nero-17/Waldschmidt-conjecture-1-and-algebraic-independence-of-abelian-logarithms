import Q484.CrystalFull.TransportSourceOver
import Q484.CrystalFull.TransportMarkedResidue
import Q484.CrystalFull.TransportLiftDoubleActual
import Q484.CrystalFull.LiftShortActionsIntegral
namespace Q484.Crystal
open MvPowerSeries Filter IsLocalRing Q484.CrystalFull
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 12000000

set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
private theorem transport_source_at_replace {e : ℕ}
    {E D W : WeierstrassCurve.Affine (traceTransportBall K)}
    [E.IsElliptic] [D.IsElliptic] [W.IsElliptic]
    {Q : Matrix (Fin 2) (Fin 2) K}
    {Z : ∀ n : ℕ, Matrix (Fin 2) (Fin 2) (traceTransportBall K ⧸ (Ideal.span {(p:traceTransportBall K)})^(n+1))}
    (h : E = D) (d : TransportSourceAt p e E W Q Z) : TransportSourceAt p e D W Q Z := by
  subst D
  exact d

theorem transport_lift_after_glue

    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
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
    [IsLocalHom α] :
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
        ∃ v : WeierstrassCurve.VariableChange (integralPart O.toSubring H),
          v.map ((residue O).comp j) • Y₀ = Y i ∧
          (∀ x : Y₀.toAffine.Point, x ≠ 0 →
            affineCoords (Y i).toAffine (mark x) false = traceChangeX (v.map ((residue O).comp j)) (affineCoords Y₀.toAffine x false) ∧
            affineCoords (Y i).toAffine (mark x) true = traceChangeY (v.map ((residue O).comp j))
              (affineCoords Y₀.toAffine x false) (affineCoords Y₀.toAffine x true)) ∧
          (∀ c d : F, 12*c = D.b₂ → 12*d = (v.map (O.toSubring.subtype.comp j) • D).b₂ →
            traceGauge (-d) * transportVariableMatrix D (v.map (O.toSubring.subtype.comp j)) * traceGauge c =
            !![(O.toSubring.subtype.comp j) v.u,0;0,(O.toSubring.subtype.comp j) (↑v.u⁻¹)]) ∧
        LiftShortAction D a (Q.val.map N.val) ∧
        (∀ m : ℕ, ∀ x, mark (red ((a ^ m) x)) = (β i ^ m) (mark (red x))) ∧
        let T : WeierstrassCurve.Affine O := v.map j • A₀
        let Z₀ : WeierstrassCurve F := T.map (algebraMap O F)
        let w := v.map ((algebraMap O F).comp j)
        w • D = Z₀ ∧
        ∃ (e : D.toAffine.Point ≃+ Z₀.toAffine.Point)
          (b : AddMonoid.End Z₀.toAffine.Point) (U₀ : Bool × Bool → MvPolynomial Bool F)
          (P₀ : Matrix (Fin 2) (Fin 2) F),
          (∀ x : D.toAffine.Point, x ≠ 0 →
            affineCoords Z₀.toAffine (e x) false = traceChangeX w (affineCoords D.toAffine x false) ∧
            affineCoords Z₀.toAffine (e x) true = traceChangeY w (affineCoords D.toAffine x false)
              (affineCoords D.toAffine x true)) ∧
          (∀ x, e (a x) = b (e x)) ∧ represents Z₀ U₀ b ∧ LiftShortAction Z₀ b P₀ ∧
          P₀ * !![(w.u:F),0;0,(↑w.u⁻¹:F)] = !![(w.u:F),0;0,(↑w.u⁻¹:F)] * Q.val.map N.val ∧
          ∃ ρ : Z₀.toAffine.Point →+ (Y i).toAffine.Point, Function.Surjective ρ ∧
            TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) Z₀ (Y i) ρ ∧
            (∀ x, ρ (e x) = mark (red x)) ∧
            (∀ n : ℕ, ∀ x, ρ ((b ^ n) x) = (β i ^ n) (ρ x)) ∧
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
        ∃ v' : WeierstrassCurve.VariableChange (integralPart O.toSubring H),
          v'.map ((residue O).comp j') • Y₀' = Y i' ∧
          (∀ x : Y₀'.toAffine.Point, x ≠ 0 →
            affineCoords (Y i').toAffine (mark' x) false = traceChangeX (v'.map ((residue O).comp j')) (affineCoords Y₀'.toAffine x false) ∧
            affineCoords (Y i').toAffine (mark' x) true = traceChangeY (v'.map ((residue O).comp j'))
              (affineCoords Y₀'.toAffine x false) (affineCoords Y₀'.toAffine x true)) ∧
          (∀ c d : F, 12*c = D'.b₂ → 12*d = (v'.map (O.toSubring.subtype.comp j') • D').b₂ →
            traceGauge (-d) * transportVariableMatrix D' (v'.map (O.toSubring.subtype.comp j')) * traceGauge c =
            !![(O.toSubring.subtype.comp j') v'.u,0;0,(O.toSubring.subtype.comp j') (↑v'.u⁻¹)]) ∧
        LiftShortAction D' a' (Q'.val.map N.val) ∧
        (∀ m : ℕ, ∀ x, mark' (red' ((a' ^ m) x)) = (β i' ^ m) (mark' (red' x))) ∧
        let T' : WeierstrassCurve.Affine O := v'.map j' • A₀'
        let Z₀' : WeierstrassCurve F := T'.map (algebraMap O F)
        let w' := v'.map ((algebraMap O F).comp j')
        w' • D' = Z₀' ∧
        ∃ (e' : D'.toAffine.Point ≃+ Z₀'.toAffine.Point)
          (b' : AddMonoid.End Z₀'.toAffine.Point) (U₀' : Bool × Bool → MvPolynomial Bool F)
          (P₀' : Matrix (Fin 2) (Fin 2) F),
          (∀ x : D'.toAffine.Point, x ≠ 0 →
            affineCoords Z₀'.toAffine (e' x) false = traceChangeX w' (affineCoords D'.toAffine x false) ∧
            affineCoords Z₀'.toAffine (e' x) true = traceChangeY w' (affineCoords D'.toAffine x false)
              (affineCoords D'.toAffine x true)) ∧
          (∀ x, e' (a' x) = b' (e' x)) ∧ represents Z₀' U₀' b' ∧ LiftShortAction Z₀' b' P₀' ∧
          P₀' * !![(w'.u:F),0;0,(↑w'.u⁻¹:F)] = !![(w'.u:F),0;0,(↑w'.u⁻¹:F)] * Q'.val.map N.val ∧
          ∃ ρ' : Z₀'.toAffine.Point →+ (Y i').toAffine.Point, Function.Surjective ρ' ∧
            TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) Z₀' (Y i') ρ' ∧
            (∀ x, ρ' (e' x) = mark' (red' x)) ∧
            (∀ n : ℕ, ∀ x, ρ' ((b' ^ n) x) = (β i' ^ n) (ρ' x)) ∧
        ∃ (_ : DecidableEq Z₀.toAffine.FunctionField) (atlas : TraceAtlas Z₀.toAffine)
          (u : Z₀.toAffine.FunctionField →ₐ[F] Z₀.toAffine.FunctionField)
          (G : Module.End F (transportH1 Z₀)), tracePullEval atlas b u ∧ transportCohomRealizes Z₀ Z₀ u G ∧
        ∃ (_ : DecidableEq Z₀'.toAffine.FunctionField) (atlas' : TraceAtlas Z₀'.toAffine)
          (u' : Z₀'.toAffine.FunctionField →ₐ[F] Z₀'.toAffine.FunctionField)
          (G' : Module.End F (transportH1 Z₀')), tracePullEval atlas' b' u' ∧ transportCohomRealizes Z₀' Z₀' u' G' ∧
        ∀ (k₀ : Subfield (ResidueField (traceTransportBall K))),
          (∀ l, ResidueField.map α (jetModelCoeffs (Y i) l) ∈ k₀) →
          (∀ l, ResidueField.map α (jetModelCoeffs (Y i') l) ∈ k₀) →
          let S := transportPreimage ((ResidueField.map α).comp (residue O)) k₀
          letI : Algebra S F := ((algebraMap O F).comp S.subtype).toAlgebra
          let δ := α.comp S.subtype
          ∃ (X X' : WeierstrassCurve.Affine S) (good : X.IsElliptic) (good' : X'.IsElliptic),
          letI := good
          letI := good'
          X.map S.subtype = T ∧ X'.map S.subtype = T' ∧
          let D₁ : WeierstrassCurve F := X.map (algebraMap S F)
          let D₁' : WeierstrassCurve F := X'.map (algebraMap S F)
          ∃ (hX : Z₀ = D₁) (hX' : Z₀' = D₁'),
          let u₁ := transportPullCast hX u
          let u₁' := transportPullCast hX' u'
          ∀ {R : Type} [CommRing R] [IsDomain R] [CharZero R] {r : ℕ} [Algebra ℤ_[p] R]
            [IsAdicComplete (Ideal.span {(p:R)}) R]
            [IsAdicComplete (Ideal.span {(p:MvPowerSeries (Fin 5) R)}) (MvPowerSeries (Fin 5) R)]
     (J₀ : WeierstrassCurve R) [J₀.IsElliptic]
    (hq : 1 < p^r) (hc : ∀ x : R, x^(p^r)-x ∈ Ideal.span {(p:R)})
    (hx : ¬ IsUnit (p:R))
    (hu : ¬ IsUnit (p:MvPowerSeries (Fin 5) R)) (hv : ¬ IsUnit (p:traceTransportBall K))
    (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hp : 1 < (p:ℝ)) (hπ : ‖(p:K)‖ = 1/(p:ℝ)),
      (Y i).map (ResidueField.map α) = J₀.map ((residue (traceTransportBall K)).comp (f.codRestrict (traceTransportBall K) hf)) →
      (Y i').map (ResidueField.map α) = J₀.map ((residue (traceTransportBall K)).comp (f.codRestrict (traceTransportBall K) hf)) →
    let A := jetModelUniversal J₀
    let W := A.map (traceIntegralConstant f hf)
    let E := fun t : {x : (Fin 5) → K // ∀ i, ‖x i‖ < 1} => A.map (traceIntegralEval f hf t.val t.property)
    let M := fun i : (Fin 5) => (traceCompleteConnection A hu
      ((pderiv i : Derivation R (MvPowerSeries (Fin 5) R) (MvPowerSeries (Fin 5) R)).restrictScalars ℤ_[p])).map
        (MvPowerSeries.map f)
    ∃ P B : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K),
      P.map constantCoeff = 1 ∧ B.map constantCoeff = 1 ∧ P * B = 1 ∧ B * P = 1 ∧
      (∀ i, P.map (pderiv i) = M i * P) ∧ (∀ i, B.map (pderiv i) = -(B * M i)) ∧
      (∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 (((p^r:ℕ) : ℝ) * d.degree) ∧
        ‖coeff d (B i j)‖ ≤ max 1 (((p^r:ℕ) : ℝ) * d.degree)) ∧
      ∃ k : TraceFrobRelated p r W W, ∃ U : Matrix (Fin 2) (Fin 2) K,
      U * (k.matrix hv).map (traceTransportBall K).subtype = 1 ∧
      (k.matrix hv).map (traceTransportBall K).subtype * U = 1 ∧
      ∃ s t : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1},
        T.map α = E s ∧ T'.map α = E t ∧ X.map δ = E s ∧ X'.map δ = E t ∧
        (∀ k, s.val k = (traceTransportBall K).subtype (jetModelCoeffs (T.map α) k) -
          f (jetModelCoeffs J₀ k)) ∧
        (∀ k, t.val k = (traceTransportBall K).subtype (jetModelCoeffs (T'.map α) k) -
          f (jetModelCoeffs J₀ k)) ∧
      let L := traceGauge (transportShortEntry (E t)) * P.map (traceTransportValue t.val) *
        B.map (traceTransportValue s.val) * traceGauge (-transportShortEntry (E s))
      let C := traceGauge (transportShortEntry (E s)) * P.map (traceTransportValue s.val) *
        B.map (traceTransportValue t.val) * traceGauge (-transportShortEntry (E t))
      L * C = 1 ∧ C * L = 1 ∧ C = L⁻¹ ∧ C.det = 1 ∧


        ∀ (Z : ∀ n : ℕ,
          let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
          {X : Matrix (Fin 2) (Fin 2) (traceTransportBall K ⧸ J) //
            TransportReferenceValue (traceTransportPadicPD p _) p (n+1)
              (W.map (Ideal.Quotient.mk J)) X}),
        ∀    {VT ST UT ZT : Type} [CommRing VT] [CommRing ST]
      [CommRing UT] [CommRing ZT]
      [Algebra (↥S) VT] [Algebra (↥S) ST]
      [Algebra (↥S) UT] [Algebra (↥S) ZT]
      [Algebra X.CoordinateRing ST] [Algebra (pdInfinityRing X) ST] [Algebra VT ST] [Algebra (pdAffineIntersection X) ST] [Algebra (pdInfinityRing X) VT]
      [IsScalarTower (↥S) X.CoordinateRing ST] [IsScalarTower (↥S) (pdInfinityRing X) ST] [IsScalarTower (↥S) VT ST]
      [IsScalarTower (↥S) (pdAffineIntersection X) ST] [IsScalarTower (↥S) (pdInfinityRing X) VT]
      [IsScalarTower X.CoordinateRing (pdAffineIntersection X) ST] [IsScalarTower (pdInfinityRing X) (pdAffineIntersection X) ST] [IsScalarTower (pdInfinityRing X) VT ST]
      [Algebra VT ZT] [Algebra X.CoordinateRing ZT] [Algebra UT ZT] [Algebra ST ZT] [Algebra X.CoordinateRing UT]
      [IsScalarTower (↥S) VT ZT] [IsScalarTower (↥S) X.CoordinateRing ZT] [IsScalarTower (↥S) UT ZT]
      [IsScalarTower (↥S) ST ZT] [IsScalarTower (↥S) X.CoordinateRing UT]
      [IsScalarTower VT ST ZT] [IsScalarTower X.CoordinateRing ST ZT] [IsScalarTower X.CoordinateRing UT ZT]
  (aT bT : (pdInfinityRing X)) (cT dT : X.CoordinateRing)
      [IsLocalization.Away aT (pdAffineIntersection X)] [IsLocalization.Away bT VT]
      [IsLocalization.Away (aT*bT) ST] [IsLocalization.Away (algebraMap (pdInfinityRing X) VT aT) ST]
      [IsLocalization.Away cT ST] [IsLocalization.Away dT UT]
      [IsLocalization.Away (cT*dT) ZT] [IsLocalization.Away (algebraMap X.CoordinateRing UT cT) ZT]
    (habT : IsCoprime aT bT) (hcdT : IsCoprime cT dT)
    (fT : X.CoordinateRing →ₐ[(↥S)] UT) (gT : (pdInfinityRing X) →ₐ[(↥S)] VT) (hT : (pdAffineIntersection X) →ₐ[(↥S)] ZT)
    (hfT : ∀ x, hT (algebraMap X.CoordinateRing (pdAffineIntersection X) x) = algebraMap UT ZT (fT x))
    (hgT : ∀ y, hT (algebraMap (pdInfinityRing X) (pdAffineIntersection X) y) = algebraMap VT ZT (gT y))
          (j : UT →ₐ[(↥S)] D₁.toAffine.FunctionField),
          (∀ x, j (fT x) = u₁ (algebraMap D₁.toAffine.CoordinateRing D₁.toAffine.FunctionField ((traceCurveExtension X F).affine x))) →
          (∀ x, j (algebraMap X.CoordinateRing UT x) = algebraMap D₁.toAffine.CoordinateRing D₁.toAffine.FunctionField ((traceCurveExtension X F).affine x)) →
          let X₀ := transportLiftMatrix (traceTransportBasis X).equiv (traceTransportBasis X).equiv
            (transportDoublePull (↥S) X.CoordinateRing (pdInfinityRing X) (pdAffineIntersection X)
              VT ST UT ZT aT bT cT dT habT hcdT fT gT hT hfT hgT)
          (∀ᶠ m : ℕ in atTop, (∀ n : ℕ,
            let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
            let π := Ideal.Quotient.mk J
            letI : Algebra (↥S) (traceTransportBall K ⧸ J) := (π.comp δ).toAlgebra
            TransportDoubleSource (traceTransportPadicPD p _) (n+1)
              (X.map (algebraMap (↥S) (traceTransportBall K ⧸ J))) (W.map π) p (r*m)
              (X₀.map (algebraMap (↥S) (traceTransportBall K ⧸ J))) (Z n).val)) →
        ∀    {VT' ST' UT' ZT' : Type} [CommRing VT'] [CommRing ST']
      [CommRing UT'] [CommRing ZT']
      [Algebra (↥S) VT'] [Algebra (↥S) ST']
      [Algebra (↥S) UT'] [Algebra (↥S) ZT']
      [Algebra X'.CoordinateRing ST'] [Algebra (pdInfinityRing X') ST'] [Algebra VT' ST'] [Algebra (pdAffineIntersection X') ST'] [Algebra (pdInfinityRing X') VT']
      [IsScalarTower (↥S) X'.CoordinateRing ST'] [IsScalarTower (↥S) (pdInfinityRing X') ST'] [IsScalarTower (↥S) VT' ST']
      [IsScalarTower (↥S) (pdAffineIntersection X') ST'] [IsScalarTower (↥S) (pdInfinityRing X') VT']
      [IsScalarTower X'.CoordinateRing (pdAffineIntersection X') ST'] [IsScalarTower (pdInfinityRing X') (pdAffineIntersection X') ST'] [IsScalarTower (pdInfinityRing X') VT' ST']
      [Algebra VT' ZT'] [Algebra X'.CoordinateRing ZT'] [Algebra UT' ZT'] [Algebra ST' ZT'] [Algebra X'.CoordinateRing UT']
      [IsScalarTower (↥S) VT' ZT'] [IsScalarTower (↥S) X'.CoordinateRing ZT'] [IsScalarTower (↥S) UT' ZT']
      [IsScalarTower (↥S) ST' ZT'] [IsScalarTower (↥S) X'.CoordinateRing UT']
      [IsScalarTower VT' ST' ZT'] [IsScalarTower X'.CoordinateRing ST' ZT'] [IsScalarTower X'.CoordinateRing UT' ZT']
  (aT' bT' : (pdInfinityRing X')) (cT' dT' : X'.CoordinateRing)
      [IsLocalization.Away aT' (pdAffineIntersection X')] [IsLocalization.Away bT' VT']
      [IsLocalization.Away (aT'*bT') ST'] [IsLocalization.Away (algebraMap (pdInfinityRing X') VT' aT') ST']
      [IsLocalization.Away cT' ST'] [IsLocalization.Away dT' UT']
      [IsLocalization.Away (cT'*dT') ZT'] [IsLocalization.Away (algebraMap X'.CoordinateRing UT' cT') ZT']
    (habT' : IsCoprime aT' bT') (hcdT' : IsCoprime cT' dT')
    (fT' : X'.CoordinateRing →ₐ[(↥S)] UT') (gT' : (pdInfinityRing X') →ₐ[(↥S)] VT') (hT' : (pdAffineIntersection X') →ₐ[(↥S)] ZT')
    (hfT' : ∀ x, hT' (algebraMap X'.CoordinateRing (pdAffineIntersection X') x) = algebraMap UT' ZT' (fT' x))
    (hgT' : ∀ y, hT' (algebraMap (pdInfinityRing X') (pdAffineIntersection X') y) = algebraMap VT' ZT' (gT' y))
          (j' : UT' →ₐ[(↥S)] D₁'.toAffine.FunctionField),
          (∀ x, j' (fT' x) = u₁' (algebraMap D₁'.toAffine.CoordinateRing D₁'.toAffine.FunctionField ((traceCurveExtension X' F).affine x))) →
          (∀ x, j' (algebraMap X'.CoordinateRing UT' x) = algebraMap D₁'.toAffine.CoordinateRing D₁'.toAffine.FunctionField ((traceCurveExtension X' F).affine x)) →
          let X₀' := transportLiftMatrix (traceTransportBasis X').equiv (traceTransportBasis X').equiv
            (transportDoublePull (↥S) X'.CoordinateRing (pdInfinityRing X') (pdAffineIntersection X')
              VT' ST' UT' ZT' aT' bT' cT' dT' habT' hcdT' fT' gT' hT' hfT' hgT')
          (∀ᶠ m : ℕ in atTop, (∀ n : ℕ,
            let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
            let π := Ideal.Quotient.mk J
            letI : Algebra (↥S) (traceTransportBall K ⧸ J) := (π.comp δ).toAlgebra
            TransportDoubleSource (traceTransportPadicPD p _) (n+1)
              (X'.map (algebraMap (↥S) (traceTransportBall K ⧸ J))) (W.map π) p (r*m)
              (X₀'.map (algebraMap (↥S) (traceTransportBall K ⧸ J))) (Z n).val)) →
          C⁻¹ * P₀.map ι * C = P₀'.map ι := by
  obtain ⟨H,hH,inc,N,hN,le,g⟩ := simultaneous_short_actions_integral O p single L₀ Y β rat ns
  refine ⟨H,hH,inc,N,hN,le,?_⟩
  intro i i'
  obtain ⟨V,pol,hV,Y₀,hD,a,red,mark,Q,hd,ha,hns,hs,hr,hf₀,hi,⟨v,hv₀,hcoords,hmat⟩,hQ,comm⟩ := g i
  letI := hV
  let T := v.map (integralPart O.toSubring H).subtype • V.map (integralPart O.toSubring H).subtype
  have hw := WeierstrassCurve.map_variableChange (V.map (integralPart O.toSubring H).subtype)
    (v.map (integralPart O.toSubring H).subtype) (algebraMap O F)
  obtain ⟨e,b,U₀,P₀,he,hb,hU,hP,hdiag⟩ := transport_actual_conjugate_to _ _ _ hw a _ ha _ hQ
  obtain ⟨ρ,sur,res,rel,powers⟩ := transport_marked_powers (B:=↥O) O.toSubring.subtype
    (residue O) Subtype.val_injective _ _ Y₀ (Y i) (v.map (integralPart O.toSubring H).subtype)
    e mark he hcoords red hr hs a b (β i) hb comm
  refine ⟨V,pol,hV,Y₀,hD,a,red,mark,Q,hd,ha,hns,hs,hr,hf₀,hi,v,hv₀,hcoords,hmat,hQ,comm,
    hw,e,b,U₀,P₀,he,hb,hU,hP,hdiag,ρ,sur,res,rel,powers,?_⟩
  obtain ⟨V',pol',hV',Y₀',hD',a',red',mark',Q',hd',ha',hns',hs',hr',hf₀',hi',⟨v',hv₀',hcoords',hmat'⟩,hQ',comm'⟩ := g i'
  letI := hV'
  let T' := v'.map (integralPart O.toSubring H).subtype • V'.map (integralPart O.toSubring H).subtype
  have hw' := WeierstrassCurve.map_variableChange (V'.map (integralPart O.toSubring H).subtype)
    (v'.map (integralPart O.toSubring H).subtype) (algebraMap O F)
  obtain ⟨e',b',U₀',P₀',he',hb',hU',hP',hdiag'⟩ := transport_actual_conjugate_to _ _ _ hw' a' _ ha' _ hQ'
  obtain ⟨ρ',sur',res',rel',powers'⟩ := transport_marked_powers (B:=↥O) O.toSubring.subtype
    (residue O) Subtype.val_injective _ _ Y₀' (Y i') (v'.map (integralPart O.toSubring H).subtype)
    e' mark' he' hcoords' red' hr' hs' a' b' (β i') hb' comm'
  refine ⟨V',pol',hV',Y₀',hD',a',red',mark',Q',hd',ha',hns',hs',hr',hf₀',hi',v',hv₀',hcoords',hmat',hQ',comm',
    hw',e',b',U₀',P₀',he',hb',hU',hP',hdiag',ρ',sur',res',rel',powers',?_⟩
  obtain ⟨inst,atlas,u,G,hg,hG,hmap⟩ := transport_source_over (E:=T.map α) ι _ b P₀ hP
  obtain ⟨inst',atlas',u',G',hg',hG',hmap'⟩ := transport_source_over (E:=T'.map α) ι _ b' P₀' hP'
  refine ⟨inst,atlas,u,G,hg,hG,inst',atlas',u',G',hg',hG',?_⟩
  intro k₀ mem mem' S δ
  letI : Algebra S F := ((algebraMap O F).comp S.subtype).toAlgebra
  obtain ⟨X,good,hx₁⟩ := transport_preimage_changed (O:=↥O) (integralPart O.toSubring H).subtype
    V v Y₀ (Y i) hd hv₀ (ResidueField.map α) k₀ mem
  obtain ⟨X',good',hx₂⟩ := transport_preimage_changed (O:=↥O) (integralPart O.toSubring H).subtype
    V' v' Y₀' (Y i') hd' hv₀' (ResidueField.map α) k₀ mem'
  have hδ : (traceTransportBall K).subtype.comp δ = ι.comp (algebraMap S F) :=
    RingHom.ext fun z => DFunLike.congr_fun hvα z.val
  refine ⟨X,X',good,good',hx₁,hx₂,?_⟩
  intro D₁ D₁'
  have hX := congrArg (fun T : WeierstrassCurve O => T.map (algebraMap O F)) hx₁.symm
  have hX' := congrArg (fun T : WeierstrassCurve O => T.map (algebraMap O F)) hx₂.symm
  rw [WeierstrassCurve.map_map] at hX hX'
  refine ⟨hX,hX',?_⟩
  intro u₁ u₁' R _ _ _ r _ _ _ J₀ _ hq hc hx hu hv f hf inj hp hπ hy hy' A W E M
  obtain ⟨s,has,hc₀,_⟩ := transport_actual_endpoint (F:=F) f hf J₀ α
    (integralPart O.toSubring H).subtype V v Y₀ (Y i) hd hv₀ hy
  obtain ⟨t,has',hc₀',_⟩ := transport_actual_endpoint (F:=F) f hf J₀ α
    (integralPart O.toSubring H).subtype V' v' Y₀' (Y i') hd' hv₀' hy'
  have hasX : X.map δ = E s := by
    rw [show δ = α.comp S.subtype from rfl,← WeierstrassCurve.map_map,hx₁]
    exact has
  have hasX' : X'.map δ = E t := by
    rw [show δ = α.comp S.subtype from rfl,← WeierstrassCurve.map_map,hx₂]
    exact has'
  obtain ⟨P,B,p0,b0,pb,bp,dp,db,bnd,k,U,inv,right,ev⟩ :=
    transport_lift_double_source A hq hc hx hu hv f hf inj hp hπ
  refine ⟨P,B,p0,b0,pb,bp,dp,db,bnd,k,U,inv,right,s,t,has,has',hasX,hasX',hc₀,hc₀',?_⟩
  intro L C
  obtain ⟨lc,cl,ci,cd,eq⟩ := ev s t
  refine ⟨lc,cl,ci,cd,?_⟩
  intro Z
  intro VT ST UT ZT
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ aT bT cT dT _ _ _ _ _ _ _ _ habT hcdT fT gT hT hfT hgT j hjf hj X₀ hs₁
  intro VT' ST' UT' ZT'
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ aT' bT' cT' dT' _ _ _ _ _ _ _ _ habT' hcdT' fT' gT' hT' hfT' hgT' j' hjf' hj' X₀' ht₁
  apply eq
  filter_upwards [hs₁,ht₁] with m hm hn
  exact ⟨fun n => (Z n).val, transport_source_at_replace has (hmap δ X (hasX.trans has.symm) hδ hX (p:=p) (SA₀:=ST) W aT bT cT dT habT hcdT fT gT hT hfT hgT j hjf hj (r*m) (fun n => (Z n).val) hm),
    transport_source_at_replace has' (hmap' δ X' (hasX'.trans has'.symm) hδ hX' (p:=p) (SA₀:=ST') W aT' bT' cT' dT' habT' hcdT' fT' gT' hT' hfT' hgT' j' hjf' hj' (r*m) (fun n => (Z n).val) hn)⟩
#print axioms transport_lift_after_glue
end Q484.Crystal
