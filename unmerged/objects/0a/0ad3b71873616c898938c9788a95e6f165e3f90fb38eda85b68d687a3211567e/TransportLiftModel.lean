import Q484.CrystalFull.TransportTwoRows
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

theorem transport_lift_model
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
        ∀ (O : Type u) [CommRing O] (j : O →+* F) (v : O →+* traceTransportBall K)
          (V : WeierstrassCurve O), D = V.map j → (E s) = V.map v →
          (traceTransportBall K).subtype.comp v = ι.comp j →
        ∃ (_ : DecidableEq D.toAffine.FunctionField) (atlas : TraceAtlas D.toAffine)
          (u : D.toAffine.FunctionField →ₐ[F] D.toAffine.FunctionField)
          (G : Module.End F (transportH1 D)), tracePullEval atlas a u ∧ transportCohomRealizes D D u G ∧
        ∀ (X : Matrix (Fin 2) (Fin 2) O) (Y : Matrix (Fin 2) (Fin 2) (traceTransportBall K)),
          (∀ i, transportGenericPull D.toAffine D.toAffine u
            (if i = (0 : Fin 2) then (1,0) else (0,1)) (j (X i 0), j (X i 1))) →
          (∀ᶠ m : ℕ in atTop, ∀ n N : ℕ,
            let q := Ideal.Quotient.mk ((Ideal.span {(p:traceTransportBall K)})^(n+1))
            ∀ H : TraceFrobAction (traceTransportPadicPD p _) N
              ((E s).map q) (W.map q) (p^(r*m)), TransportLiftDiagram H ((X.map v).map q) (Y.map q)) →
          C⁻¹ * Q.map ι * C = traceGauge (transportShortEntry (E t)) * P.map (traceTransportValue t.val) *
            Y.map (traceTransportBall K).subtype * B.map (traceTransportValue t.val) * traceGauge (-transportShortEntry (E t)) := by

  intro W E M
  obtain ⟨P,B,p0,b0,pb,bp,dp,db,bnd,k,U,inv,right,ev⟩ :=
    transport_lift_disk ι A hq hc hx hu hv f hf inj hp hπ
  refine ⟨P,B,p0,b0,pb,bp,dp,db,bnd,k,U,inv,right,?_⟩
  intro s t L C
  obtain ⟨lc,cl,ci,cd,eq⟩ := ev s t
  refine ⟨lc,cl,ci,cd,?_⟩
  intro D _ a Q hQ O _ j v V hD hs hv'
  have hb : ι D.b₂ = ((E s).a₁:K)^2 + 4*((E s).a₂:K) := by
    rw [hD,hs]
    have em (z : O) : (v z : K) = ι (j z) := DFunLike.congr_fun hv' z
    change ι (j V.a₁ ^ 2 + 4 * j V.a₂) = (v V.a₁:K)^2 + 4*(v V.a₂:K)
    rw [em,em,map_add,map_pow,map_mul,map_ofNat]
  obtain ⟨inst,atlas,u,G,hg,hG,out⟩ := eq D a Q hQ hb
  refine ⟨inst,atlas,u,G,hg,hG,?_⟩
  intro X Y row sq
  apply out (X.map v) Y _ sq
  have hmat := transport_generic_two_rows D u G hG (X.map j) row
  rw [← hmat]
  ext i l
  exact DFunLike.congr_fun hv' (X i l)
#print axioms transport_lift_model
end Q484.Crystal
