import Q484.CrystalFull.TransportDoubleReduced
import Q484.CrystalFull.TransportLiftReduced
namespace Q484.Crystal
open MvPowerSeries Filter
universe u
variable {R K σ : Type u} [CommRing R] [IsDomain R] [CharZero R] [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] [Fintype σ]
    {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] [Algebra ℤ_[p] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries σ R)}) (MvPowerSeries σ R)]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 5500000

theorem transport_lift_double_reduced
    {F : Type u} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F] (ι : F →+* K)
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
      ∀ s t : {x : σ → K // ∀ i, ‖x i‖ < 1},
      let L := traceGauge (transportShortEntry (E t)) * P.map (traceTransportValue t.val) *
        B.map (traceTransportValue s.val) * traceGauge (-transportShortEntry (E s))
      let C := traceGauge (transportShortEntry (E s)) * P.map (traceTransportValue s.val) *
        B.map (traceTransportValue t.val) * traceGauge (-transportShortEntry (E t))
      L * C = 1 ∧ C * L = 1 ∧ C = L⁻¹ ∧ C.det = 1 ∧


      ∀ (D : WeierstrassCurve F) [D.IsElliptic] (a : AddMonoid.End D.toAffine.Point)
        (Q : Matrix (Fin 2) (Fin 2) F), Q484.CrystalFull.LiftShortAction D a Q →
        ι D.b₂ = ((E s).a₁:K)^2 + 4*((E s).a₂:K) →
        ∃ (_ : DecidableEq D.toAffine.FunctionField) (atlas : TraceAtlas D.toAffine)
          (u : D.toAffine.FunctionField →ₐ[F] D.toAffine.FunctionField)
          (G : Module.End F (transportH1 D)), tracePullEval atlas a u ∧ transportCohomRealizes D D u G ∧
        ∀ {RA RW : Type u} [CommRing RA] [CommRing RW]
          (α : RA →+* traceTransportBall K) (β : RW →+* traceTransportBall K)
          (A₀ : WeierstrassCurve.Affine RA) (W₀ : WeierstrassCurve.Affine RW)
          [A₀.IsElliptic] [W₀.IsElliptic]
          (X₀ : Matrix (Fin 2) (Fin 2) RA) (Y₀ : Matrix (Fin 2) (Fin 2) RW),
          A₀.map α = E s → W₀.map β = W →
          (X₀.map α).map (traceTransportBall K).subtype = (transportCohomMatrix D D G).map ι →
          (∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
            let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
            letI : Algebra RA (traceTransportBall K ⧸ J) := ((Ideal.Quotient.mk J).comp α).toAlgebra
            letI : Algebra RW (traceTransportBall K ⧸ J) := ((Ideal.Quotient.mk J).comp β).toAlgebra
            ∀ H : TraceFrobAction (traceTransportPadicPD p (traceTransportBall K ⧸ J)) (p^(n+1))
              (A₀.map (algebraMap RA (traceTransportBall K ⧸ J)))
              (W₀.map (algebraMap RW (traceTransportBall K ⧸ J))) (p^(r*m)),
            TransportLiftDiagram H (X₀.map (algebraMap RA (traceTransportBall K ⧸ J)))
              (Y₀.map (algebraMap RW (traceTransportBall K ⧸ J)))) →
          C⁻¹ * Q.map ι * C = traceGauge (transportShortEntry (E t)) * P.map (traceTransportValue t.val) *
            (Y₀.map β).map (traceTransportBall K).subtype * B.map (traceTransportValue t.val) * traceGauge (-transportShortEntry (E t)) := by
  intro W E M
  obtain ⟨P,B,p0,b0,pb,bp,dp,db,bnd,k,U,inv,right,ev⟩ :=
    transport_lift_reduced ι A hq hc hx hu hv f hf inj hp hπ
  refine ⟨P,B,p0,b0,pb,bp,dp,db,bnd,k,U,inv,right,?_⟩
  intro s t L C
  obtain ⟨lc,cl,ci,cd,eq⟩ := ev s t
  refine ⟨lc,cl,ci,cd,?_⟩
  intro D _ a Q hQ hb
  obtain ⟨inst,atlas,u,G,hg,hG,hmap⟩ := eq D a Q hQ hb
  refine ⟨inst,atlas,u,G,hg,hG,?_⟩
  intro RA RW _ _ α β A₀ W₀ _ _ X₀ Y₀ ha hw he h
  apply hmap (X₀.map α) (Y₀.map β) he
  filter_upwards [h] with m hm
  intro n
  exact transport_double_reduced α β A₀ W₀ X₀ Y₀ ha hw rfl rfl n (p^(r*m)) (hm n)
#print axioms transport_lift_double_reduced
end Q484.Crystal
