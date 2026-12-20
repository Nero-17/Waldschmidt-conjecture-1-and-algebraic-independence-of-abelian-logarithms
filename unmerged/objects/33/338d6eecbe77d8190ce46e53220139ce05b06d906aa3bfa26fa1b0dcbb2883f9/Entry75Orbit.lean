import Q484.JointCrystal.Entry75SpecialCoeffs
import Q484.JointCrystal.Entry75RowPhysical
import Q484.JointCrystal.Entry75RowBasis
import Q484.JointCrystal.Entry75RowAction
import Q484.JointCrystal.Entry75BettiPeriods
import Q484.JointCrystal.Entry75SumTranspose
import Q484.JointCrystal.Entry75Plain
import Q484.SingleCrystal.OrbitWindow
import Q484.SingleCrystal.CurvePhysicalInput
import Q484.JointCrystal.Entry75Variables
namespace Q484.JointCrystal
open NumberField
open Q484.Crystal Q484.CrystalFull Q484.Height Q484.Criterion Q484.Readout MvPolynomial Module
variable {I K F : Type} [LinearOrder I] [Fintype I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
  [Field F] [CharZero F] [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
  {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {r : Basis (Fin 2) K M} {s : Basis (Fin 2) K N} {e : M ≃ₗ[K] N}
  {f : M →ₗ[K] M} {v : N →ₗ[K] N} {A : Matrix (Fin 2) (Fin 2) F}
local notation "J" => PairIndex I
local notation "T" => LinearMap.toMatrix s s v
local notation "L" => LinearMap.toMatrix r s e.toLinearMap

set_option maxHeartbeats 2800000
theorem entry75Orbit {H : Type*} [AddCommGroup H] [Nontrivial H] [IsAlgClosed K] [IsAlgClosed F] [DecidableEq F]
    (action : CurveAction r s e f v A.transpose)
    (Bp : Matrix (Fin 2) (Fin 2) K) (bp : Bp = (L).transpose)
    (E : WeierstrassCurve F) [E.IsElliptic] (α : AddMonoid.End E.toAffine.Point)
    (lift : LiftShortAction E α A)
    (β : AddMonoid.End H) (red : E.toAffine.Point →+ H) (surj : Function.Surjective red)
    (comm : ∀ P, red (α P) = β (red P)) (ns : ∀ n : ℤ, ∃ x, β x ≠ n • x)
    (δ : AddMonoid.End H) (d b : ℕ) (dual : ∀ P, δ (β P) = d • P)
    (diff : ∀ P, (1 - δ) ((1 - β) P) = b • P)
    {C₀ : Type} [AddCommGroup C₀] [Module ℚ C₀] (basis : Basis (Fin 2) ℚ C₀)
    (period : transportH1 E → C₀ →ₗ[ℚ] ℂ) (σ : F →+* ℂ)
    (u : Module.End ℚ C₀)
    (add : ∀ v w, period (v + w) = period v + period w)
    (scal : ∀ (a : F) v c, period (a • v) c = σ a * period v c)
    (natural : ∀ [DecidableEq E.toAffine.FunctionField] (atlas : TraceAtlas E.toAffine)
      (pull : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
      (G : Module.End F (transportH1 E)), tracePullEval atlas α pull →
      transportCohomRealizes E E pull G → ∀ v c, period (G v) c = period v (u c))
    (regular : (entry75Periods E basis period).det ≠ 0)
    (s' : Basis (Fin 2) K N)
    (alg : ∀ i j, LinearMap.toMatrix s' s (LinearMap.id : N →ₗ[K] N) i j ∈ Set.range (algebraMap F K))
    (a : ℤ) (ha : a ≠ 0) (l : I → Fin 2 → K) (g : J → K)
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
    (data : CurvePhysicalInput prime place e₀ (scaledMarks (a : K) l g)
      Bp U D m) :
    entry75SumStatement F (LinearMap.toMatrix s' s' v).transpose ((((d:ℤ)+1-b):ℤ):F) (d:F) (originalMarks l g) ∧
    entry75PlainStatement F (LinearMap.toMatrix s' s' v).transpose ((((d:ℤ)+1-b):ℤ):F) (d:F) := by
  obtain ⟨B,X,hb,inter⟩ := entry75BettiOfLift E basis period σ A α lift u add scal natural regular
  obtain ⟨ht, hd', sep⟩ := entry75SpecialCoeffs E α lift β red surj comm ns _ d
    (entry75Dual β δ d b dual diff) σ B X hb inter
  obtain ⟨conj, det⟩ := entry75RowAction action Bp bp
  have gen := entry75RowGen A Bp (T).transpose det conj ((d:ℤ)+1-b) d sep ht hd' a ha l g U hu
    (CurveTestWindow.physical e₀ _ _ U (U * D) _ (by rw [Matrix.det_mul,hd,mul_one])
      hu (curve_rawFrame_pure U D m)
      ((CurvePhysicalInput.chosen prime place hu (by rw [hd]; exact one_ne_zero) data).window.station.orbit.toTests planes))
  obtain ⟨yt, yd, orbit, marks⟩ := entry75RowBasis F s s' v (originalMarks l g) alg gen
  obtain ⟨_, _, tr, dt⟩ := action.spec
  have claim := entry75Sum (entry75Ideal orbit ((((d:ℤ)+1-b):ℤ):F) (d:F)
    (by rw [yt, Matrix.trace_transpose, tr, Matrix.trace_transpose, ht])
    (by rw [yd, Matrix.det_transpose, dt, Matrix.det_transpose, hd'])
    (originalMarks l g) marks)
  exact ⟨claim, entry75Plain claim⟩

#print axioms entry75Orbit
end Q484.JointCrystal
