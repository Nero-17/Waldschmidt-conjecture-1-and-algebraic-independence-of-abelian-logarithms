import Q484.JointCrystal.Entry75Gauge

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Module
variable {F H : Type*} [Field F] [CharZero F] [AddCommGroup H] [Module ℚ H]
    (E : WeierstrassCurve F) [E.IsElliptic] (b : Basis (Fin 2) ℚ H)
    (period : transportH1 E → H →ₗ[ℚ] ℂ)
local notation "M₂" => Matrix (Fin 2) (Fin 2)

noncomputable def entry75Periods : M₂ ℂ :=
  Matrix.of fun i j => period ((traceTransportBasis E.toAffine).equiv
    (if i = 0 then (1,0) else (0,1))) (b j)

set_option maxHeartbeats 1600000
theorem entry75BettiPeriods (σ : F →+* ℂ) (A : M₂ F)
    (G : Module.End F (transportH1 E)) (u : Module.End ℚ H)
    (short : A = traceGauge (-(E.b₂/12)) * transportCohomMatrix E E G * traceGauge (E.b₂/12))
    (add : ∀ v w, period (v + w) = period v + period w)
    (scal : ∀ (a : F) v c, period (a • v) c = σ a * period v c)
    (natural : ∀ v c, period (G v) c = period v (u c))
    (regular : (entry75Periods E b period).det ≠ 0) :
    ∃ B : M₂ ℂ, B.det ≠ 0 ∧ B * (algebraMap ℚ ℂ).mapMatrix (LinearMap.toMatrix b b u) =
      σ.mapMatrix A * B := by
  let R := (traceTransportBasis E.toAffine).equiv
  have expand (z : F × F) (c : H) :
      period (R z) c = σ z.1 * period (R (1,0)) c + σ z.2 * period (R (0,1)) c := by
    have eq : R z = z.1 • R (1,0) + z.2 • R (0,1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    rw [eq, add, LinearMap.add_apply, scal, scal]
  have right (w : transportH1 E) (j : Fin 2) :
      ∑ k, period w (b k) * algebraMap ℚ ℂ (LinearMap.toMatrix b b u k j) =
        period (G w) (b j) := by
    rw [natural]
    nth_rw 1 [← b.sum_repr (u (b j))]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, LinearMap.toMatrix_apply, Algebra.smul_def, mul_comm]
  have inter : entry75Periods E b period * (algebraMap ℚ ℂ).mapMatrix (LinearMap.toMatrix b b u) =
      σ.mapMatrix (transportCohomMatrix E E G) * entry75Periods E b period := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    let w := R (if i = 0 then (1,0) else (0,1))
    change (∑ k, period w (b k) * algebraMap ℚ ℂ (LinearMap.toMatrix b b u k j)) = _
    rw [right]
    have h := expand (R.symm (G w)) (b j)
    rw [LinearEquiv.apply_symm_apply] at h
    rw [h]
    unfold w
    fin_cases i <;> simp [R, Fin.sum_univ_two, entry75Periods, transportCohomMatrix,
      traceTransportRowMatrix]
  refine ⟨σ.mapMatrix (traceGauge (-(E.b₂/12))) * entry75Periods E b period, ?_, ?_⟩
  · rw [Matrix.det_mul]
    refine mul_ne_zero ?_ regular
    simp [traceGauge, Matrix.det_fin_two]
  · rw [short, map_mul, map_mul, Matrix.mul_assoc, inter]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (σ.mapMatrix (traceGauge (E.b₂/12))), ← map_mul,
      trace_gauge_mul_neg, map_one, one_mul]

#print axioms entry75BettiPeriods

theorem entry75BettiOfLift [DecidableEq F] (σ : F →+* ℂ) (A : M₂ F)
    (α : AddMonoid.End E.toAffine.Point) (lift : LiftShortAction E α A)
    (u : Module.End ℚ H)
    (add : ∀ v w, period (v + w) = period v + period w)
    (scal : ∀ (a : F) v c, period (a • v) c = σ a * period v c)
    (natural : ∀ [DecidableEq E.toAffine.FunctionField] (atlas : TraceAtlas E.toAffine)
      (pull : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
      (G : Module.End F (transportH1 E)), tracePullEval atlas α pull →
      transportCohomRealizes E E pull G → ∀ v c, period (G v) c = period v (u c))
    (regular : (entry75Periods E b period).det ≠ 0) :
    ∃ (B : M₂ ℂ) (X : M₂ ℚ), B.det ≠ 0 ∧
      B * (algebraMap ℚ ℂ).mapMatrix X = σ.mapMatrix A * B := by
  obtain ⟨inst, atlas, pull, G, hα, hG, short⟩ := lift
  letI := inst
  obtain ⟨B, hb, inter⟩ := entry75BettiPeriods E b period σ A G u short add scal
    (natural atlas pull G hα hG) regular
  exact ⟨B, LinearMap.toMatrix b b u, hb, inter⟩

#print axioms entry75BettiOfLift
end Q484.JointCrystal
