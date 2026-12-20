import Q484.CrystalFull.TransportReferenceIntegralGlue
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
set_option maxHeartbeats 18000000

set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
private theorem transport_chosen_at_replace {e : ℕ}
    {E D W : WeierstrassCurve.Affine (traceTransportBall K)}
    [E.IsElliptic] [D.IsElliptic] [W.IsElliptic]
    {Q : Matrix (Fin 2) (Fin 2) K}
    {Z : ∀ n : ℕ, Matrix (Fin 2) (Fin 2) (traceTransportBall K ⧸ (Ideal.span {(p:traceTransportBall K)})^(n+1))}
    (h : E = D) (d : TransportSourceAt p e E W Q Z) : TransportSourceAt p e D W Q Z := by
  subst D
  exact d

theorem transport_lift_chosen_pair
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F)
    [Algebra (ZMod p) (ResidueField O)] [Algebra.IsAlgebraic (ZMod p) (ResidueField O)]
    (ι : F →+* K) (α : O →+* traceTransportBall K)
    (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))
    [IsLocalHom α]
    (T T' : WeierstrassCurve.Affine O) [T.IsElliptic] [T'.IsElliptic]
    (D₂ : WeierstrassCurve (ResidueField O)) [D₂.IsElliptic]
    (ht : T.map (residue O) = D₂) (ht' : T'.map (residue O) = D₂) :
    let Z₀ : WeierstrassCurve F := T.map (algebraMap O F)
    let Z₀' : WeierstrassCurve F := T'.map (algebraMap O F)
    ∀ (b : AddMonoid.End Z₀.toAffine.Point) (b' : AddMonoid.End Z₀'.toAffine.Point)
      (P₀ P₀' : Matrix (Fin 2) (Fin 2) F),
      LiftShortAction Z₀ b P₀ → LiftShortAction Z₀' b' P₀' →
        ∃ (_ : DecidableEq Z₀.toAffine.FunctionField) (atlas : TraceAtlas Z₀.toAffine)
          (u : Z₀.toAffine.FunctionField →ₐ[F] Z₀.toAffine.FunctionField)
          (G : Module.End F (transportH1 Z₀)), tracePullEval atlas b u ∧ transportCohomRealizes Z₀ Z₀ u G ∧
        ∃ (_ : DecidableEq Z₀'.toAffine.FunctionField) (atlas' : TraceAtlas Z₀'.toAffine)
          (u' : Z₀'.toAffine.FunctionField →ₐ[F] Z₀'.toAffine.FunctionField)
          (G' : Module.End F (transportH1 Z₀')), tracePullEval atlas' b' u' ∧ transportCohomRealizes Z₀' Z₀' u' G' ∧
      ∀ (k₀ : Subfield (ResidueField (traceTransportBall K))),
        (∀ l, ResidueField.map α (jetModelCoeffs D₂ l) ∈ k₀) →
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
      D₂.map (ResidueField.map α) = J₀.map ((residue (traceTransportBall K)).comp (f.codRestrict (traceTransportBall K) hf)) →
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
  classical
  intro Z₀ Z₀' b b' P₀ P₀' hP hP'
  obtain ⟨inst,atlas,u,G,hg,hG,hmap⟩ := transport_source_over (E:=T.map α) ι _ b P₀ hP
  obtain ⟨inst',atlas',u',G',hg',hG',hmap'⟩ := transport_source_over (E:=T'.map α) ι _ b' P₀' hP'
  refine ⟨inst,atlas,u,G,hg,hG,inst',atlas',u',G',hg',hG',?_⟩
  intro k₀ coeffs S
  intro δ
  letI : Algebra S F := ((algebraMap O F).comp S.subtype).toAlgebra
  have cm (A : WeierstrassCurve O) (hA : A.map (residue O) = D₂) (l : Fin 5) :
      ((ResidueField.map α).comp (residue O)) (jetModelCoeffs A l) ∈ k₀ := by
    have h₀ := coeffs l
    rw [← hA] at h₀
    fin_cases l <;> exact h₀
  obtain ⟨X,good,hx₁⟩ := transport_preimage_curve ((ResidueField.map α).comp (residue O)) k₀ T (cm T ht)
  obtain ⟨X',good',hx₂⟩ := transport_preimage_curve ((ResidueField.map α).comp (residue O)) k₀ T' (cm T' ht')
  have hδ : (traceTransportBall K).subtype.comp δ = ι.comp (algebraMap S F) :=
    RingHom.ext fun z => DFunLike.congr_fun hvα z.val
  refine ⟨X,X',good,good',hx₁,hx₂,?_⟩
  intro D₁ D₁'
  have hX := congrArg (fun T : WeierstrassCurve O => T.map (algebraMap O F)) hx₁.symm
  have hX' := congrArg (fun T : WeierstrassCurve O => T.map (algebraMap O F)) hx₂.symm
  rw [WeierstrassCurve.map_map] at hX hX'
  refine ⟨hX,hX',?_⟩
  intro u₁ u₁' R _ _ _ r _ _ _ J₀ _ hq hc hx hu hv f hf inj hp hπ align A W E M₀
  have alignT (B : WeierstrassCurve O) (hB : B.map (residue O) = D₂) :
      (B.map α).map (residue _) = J₀.map ((residue (traceTransportBall K)).comp (f.codRestrict (traceTransportBall K) hf)) := by
    have comp : (residue (traceTransportBall K)).comp α = (ResidueField.map α).comp (residue O) :=
      RingHom.ext fun x => (ResidueField.map_residue α x).symm
    rw [WeierstrassCurve.map_map,comp,← WeierstrassCurve.map_map,hB,align]
  obtain ⟨s,has,hc₀⟩ := transport_actual_fiber f hf J₀ (T.map α) (alignT T ht)
  obtain ⟨t,has',hc₀'⟩ := transport_actual_fiber f hf J₀ (T'.map α) (alignT T' ht')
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
  exact ⟨fun n => (Z n).val, transport_chosen_at_replace has (hmap δ X (hasX.trans has.symm) hδ hX (p:=p) (SA₀:=ST) W aT bT cT dT habT hcdT fT gT hT hfT hgT j hjf hj (r*m) (fun n => (Z n).val) hm),
    transport_chosen_at_replace has' (hmap' δ X' (hasX'.trans has'.symm) hδ hX' (p:=p) (SA₀:=ST') W aT' bT' cT' dT' habT' hcdT' fT' gT' hT' hfT' hgT' j' hjf' hj' (r*m) (fun n => (Z n).val) hn)⟩
#print axioms transport_lift_chosen_pair
end Q484.Crystal
