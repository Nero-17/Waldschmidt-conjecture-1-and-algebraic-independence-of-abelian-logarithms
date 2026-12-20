import Q484.JointCrystal.Entry75Orbit
import Q484.JointCrystal.Entry75BettiComparison
open scoped TensorProduct
namespace Q484.JointCrystal
open NumberField Module Q484.Crystal Q484.CrystalFull IsLocalRing Q484.Height Q484.Criterion Q484.Readout
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
theorem entry75StationComparisonOutput {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [DecidableEq F] [IsAlgClosed F]
    (E : WeierstrassCurve F) [E.IsElliptic] (α : AddMonoid.End E.toAffine.Point)
    (d b : ℕ) (A : Matrix (Fin 2) (Fin 2) F) (lift : LiftShortAction E α A)
    (coeffs : ∀ (σ : F →+* ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℚ),
      C.det ≠ 0 → C * (algebraMap ℚ ℂ).mapMatrix X = σ.mapMatrix A * C →
      A.trace = (((d : ℤ) + 1 - b : ℤ) : F) ∧ A.det = (d : F) ∧
      ∀ n : ℤ, (A - (n : Matrix (Fin 2) (Fin 2) F)).det ≠ 0)
    {I K : Type} [LinearOrder I] [Fintype I] [Finite (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    [Field K] [CharZero K] [Algebra F K] [IsScalarTower ℚ F K] [IsAlgClosed K]
    {N : Type} [AddCommGroup N] [Module K N]
    (s : Basis (Fin 2) K N) (v : N →ₗ[K] N)
    (Bp : Matrix (Fin 2) (Fin 2) K) (det : Bp.det = 1)
    (eq : Bp⁻¹ * A.map (algebraMap F K) * Bp = (LinearMap.toMatrix s s v).transpose)
    {C₀ : Type} [AddCommGroup C₀] [Module ℚ C₀] (basis : Basis (Fin 2) ℚ C₀)
    [Algebra F ℂ] (u : Module.End ℚ C₀)
    (cmp : (ℂ ⊗[F] transportH1 E) ≃ₗ[ℂ] (C₀ →ₗ[ℚ] ℂ))
    (natural : ∀ [DecidableEq E.toAffine.FunctionField] (atlas : TraceAtlas E.toAffine)
      (pull : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
      (G : Module.End F (transportH1 E)), tracePullEval atlas α pull →
      transportCohomRealizes E E pull G → ∀ z, cmp (G.baseChange ℂ z) = (cmp z).comp u)
    (s' : Basis (Fin 2) K N)
    (alg : ∀ i j, LinearMap.toMatrix s' s (LinearMap.id : N →ₗ[K] N) i j ∈ Set.range (algebraMap F K))
    (a : ℤ) (ha : a ≠ 0) (l : I → Fin 2 → K) (g : PairIndex I → K)
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I (PairIndex I) → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
    (data : CurveStationWindow e₀ (scaledMarks (a : K) l g)
      Bp U (rawFrame U D m)) :
    entry75SumStatement F (LinearMap.toMatrix s' s' v).transpose ((((d:ℤ)+1-b):ℤ):F) (d:F) (originalMarks l g) ∧
    entry75PlainStatement F (LinearMap.toMatrix s' s' v).transpose ((((d:ℤ)+1-b):ℤ):F) (d:F) := by
  obtain ⟨period,add,scal,nat,regular⟩ := entry75BettiComparison E α basis u cmp natural
  obtain ⟨B,X,hb,inter⟩ := entry75BettiOfLift E basis period (algebraMap F ℂ) A α lift u add scal nat regular
  obtain ⟨ht,hdeg,sep⟩ := coeffs (algebraMap F ℂ) B X hb inter
  have gen := entry75RowGen A Bp _ det eq.symm ((d:ℤ)+1-b) d sep ht hdeg a ha l g U hu
    (CurveTestWindow.physical e₀ _ _ U (U * D) _ (by rw [Matrix.det_mul,hd,mul_one])
      hu (curve_rawFrame_pure U D m) (data.orbit.toTests planes))
  obtain ⟨yt, yd, orbit, marks⟩ := entry75RowBasis F s s' v (originalMarks l g) alg gen
  have unit : IsUnit Bp.det := by rw [det]; exact isUnit_one
  have tr : (LinearMap.toMatrix s s v).transpose.trace = algebraMap F K A.trace := by
    rw [← eq, Matrix.trace_mul_comm _ Bp, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Bp unit,
      Matrix.one_mul]
    simp [Matrix.trace_fin_two]
  have dt : (LinearMap.toMatrix s s v).transpose.det = algebraMap F K A.det := by
    rw [← eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, det, Ring.inverse_one,
      one_mul, mul_one]
    simp [Matrix.det_fin_two]
  have claim := entry75Sum (entry75Ideal orbit ((((d:ℤ)+1-b):ℤ):F) (d:F)
    (by rw [yt,tr,ht]) (by rw [yd,dt,hdeg]) (originalMarks l g) marks)
  exact ⟨claim, entry75Plain claim⟩

#print axioms entry75StationComparisonOutput
end Q484.JointCrystal
