import Q484.CrystalFull.TransportShort

namespace Q484.Crystal
open MvPowerSeries
universe u
variable {R K σ : Type u} [CommRing R] [IsDomain R] [CharZero R] [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] [Fintype σ]
    {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] [Algebra ℤ_[p] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries σ R)}) (MvPowerSeries σ R)]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 5500000

theorem transport_short_disk_normalized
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
      P.map (traceTransportValue t.val) * B.map (traceTransportValue t.val) = 1 ∧
      (∀ a : TraceFrobRelated p 0 (E t) (E s),
        C = traceGauge (transportShortEntry (E s)) * (a.matrix hv).map (traceTransportBall K).subtype *
          traceGauge (-transportShortEntry (E t))) ∧
      ∃ n : ℕ, ∃ a : TraceFrobRelated p (r*n) (E s) W, ∃ b : TraceFrobRelated p (r*n) (E t) W,
        IsUnit ((a.matrix hv).map (traceTransportBall K).subtype) ∧
        U^n * (a.matrix hv).map (traceTransportBall K).subtype = B.map (traceTransportValue s.val) ∧
        U^n * (b.matrix hv).map (traceTransportBall K).subtype = B.map (traceTransportValue t.val) ∧
        (a.matrix hv).map (traceTransportBall K).subtype * traceGauge (-transportShortEntry (E s)) * C =
          (b.matrix hv).map (traceTransportBall K).subtype * traceGauge (-transportShortEntry (E t)) := by
  intro W E M
  obtain ⟨V,_,prod,P,B,p0,b0,pb,bp,dp,db,bnd,ev⟩ := transport_open_disk A hq hc hx hu hv f hf inj hp hπ
  refine ⟨P,B,p0,b0,pb,bp,dp,db,bnd,?_⟩
  let h := trace_transport_power_related A r hq hc
  obtain ⟨k,hk⟩ := h.specialize hu (traceIntegralConstant f hf) hv W
    (congrArg (fun g : MvPowerSeries σ R →+* traceTransportBall K => A.map g)
      (trace_integral_constant_fixed f hf (p^r) (by omega)))
  let U := ((p^r:ℕ):K)⁻¹ • V
  let ι := (traceTransportBall K).subtype
  have inv : U * (k.matrix hv).map ι = 1 := by
    rw [← hk]
    change (((p^r:ℕ):K)⁻¹ • V) * ((h.matrix hu).map constantCoeff).map f = 1
    rw [Matrix.smul_mul,prod,inv_smul_smul₀ (show ((p^r:ℕ):K) ≠ 0 by exact_mod_cast (show p^r ≠ 0 by omega))]
  refine ⟨k,U,inv,mul_eq_one_comm.mp inv,?_⟩
  intro s t L C
  obtain ⟨ds,ps,bs,n,a,ha⟩ := ev s.val s.property
  obtain ⟨dt,pt,bt,m,b,hb⟩ := ev t.val t.property
  obtain ⟨l,c,lc,cl,ci,cd,_⟩ := trace_transport_path (transportShortEntry W)
    (transportShortEntry (E s)) (transportShortEntry (E t)) _ _ _ _ 0 0 ps pt bs bt ds dt
  rw [l,c] at lc cl ci
  rw [c] at cd
  refine ⟨lc,cl,ci,cd,pt,?_,?_⟩
  · intro z
    have nat := transport_stable_natural k hv ι U inv m n b a z
    change U^m * (b.matrix hv).map ι = B.map (traceTransportValue t.val) at hb
    change U^n * (a.matrix hv).map ι = B.map (traceTransportValue s.val) at ha
    rw [ha,hb] at nat
    unfold C
    rw [nat,← mul_assoc,mul_assoc (traceGauge _) _ (B.map _),ps,mul_one]
  · obtain ⟨a',ha'⟩ := transport_stable_add k hv ι U inv n m a
    obtain ⟨b',hb'⟩ := transport_stable_add k hv ι U inv m n b
    revert hb' b'
    rw [Nat.add_comm m n]
    intro b' hb'
    refine ⟨n+m,a',b',?_,ha'.trans ha,hb'.trans hb,?_⟩
    · apply (Matrix.isUnit_iff_isUnit_det _).mpr
      have hu' : IsUnit ((P.map (traceTransportValue s.val)).det *
          ((U^(n+m)).det * ((a'.matrix hv).map ι).det)) := by
        rw [← Matrix.det_mul, ha', ha, ← Matrix.det_mul, ps, Matrix.det_one]
        exact isUnit_one
      exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hu')
    have unit : IsUnit U := by
      apply (Matrix.isUnit_iff_isUnit_det U).mpr
      have u : IsUnit (U.det * ((k.matrix hv).map ι).det) := by
        rw [← Matrix.det_mul,inv,Matrix.det_one]
        exact isUnit_one
      exact isUnit_of_mul_isUnit_left u
    apply (unit.pow (n+m)).mul_left_cancel
    rw [← mul_assoc (U^(n+m)) _ C,← mul_assoc (U^(n+m)) ((a'.matrix hv).map _),← mul_assoc (U^(n+m)) ((b'.matrix hv).map _),ha',hb',ha,hb]
    unfold C
    simp only [mul_assoc]
    rw [← mul_assoc (traceGauge (-_)) (traceGauge _),trace_gauge_neg_mul,one_mul,
      ← mul_assoc (B.map _) (P.map _),bs,one_mul]

#print axioms transport_short_disk_normalized
end Q484.Crystal





