import Q484.CrystalFull.TransportSourceAt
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

private theorem transport_source_unique (x : K)
    {X Y : Matrix (Fin 2) (Fin 2) (traceTransportBall K)}
    (h : traceGauge x * X.map (traceTransportBall K).subtype * traceGauge (-x) =
      traceGauge x * Y.map (traceTransportBall K).subtype * traceGauge (-x)) : X = Y := by
  have unit (t : K) : IsUnit (traceGauge t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [trace_gauge_det]; exact isUnit_one)
  have e := (unit x).mul_left_cancel ((unit (-x)).mul_right_cancel h)
  ext i j
  exact Subtype.ext (congrFun (congrFun e i) j)

theorem transport_lift_double_source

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


      ∀ Q Q' : Matrix (Fin 2) (Fin 2) K,
        (∀ᶠ m : ℕ in atTop, ∃ Z : ∀ n : ℕ, Matrix (Fin 2) (Fin 2)
            (traceTransportBall K ⧸ (Ideal.span {(p:traceTransportBall K)})^(n+1)),
          TransportSourceAt p (r*m) (E s) W Q Z ∧ TransportSourceAt p (r*m) (E t) W Q' Z) →
        C⁻¹ * Q * C = Q' := by
  intro W E M
  obtain ⟨P,B,p0,b0,pb,bp,dp,db,bnd,k,U,inv,right,ev⟩ :=
    transport_short_disk_normalized A hq hc hx hu hv f hf inj hp hπ
  refine ⟨P,B,p0,b0,pb,bp,dp,db,bnd,k,U,inv,right,?_⟩
  intro s t L C
  obtain ⟨lc,cl,ci,cd,_,_,n,a,b,unit,_,_,bridge⟩ := ev s t
  refine ⟨lc,cl,ci,cd,?_⟩
  intro Q Q' h
  obtain ⟨m,Z,⟨X,hx',_⟩,⟨Y,hy',_⟩⟩ := h.exists
  have cu : IsUnit C := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [cd]; exact isUnit_one)
  rw [hx',hy']
  refine transport_source_bridge k hv (traceTransportBall K).subtype U inv n a b unit _ _ C cu bridge X Y ?_
  filter_upwards [h] with j hj
  obtain ⟨D,ha,hb⟩ := hj
  obtain ⟨X',hx'',sx⟩ := transport_source_read ha
  obtain ⟨Y',hy'',sy⟩ := transport_source_read hb
  have ex := transport_source_unique _ (hx''.symm.trans hx')
  have ey := transport_source_unique _ (hy''.symm.trans hy')
  subst X' Y'
  exact fun n => ⟨D n,sx n,sy n⟩
#print axioms transport_lift_double_source
end Q484.Crystal
