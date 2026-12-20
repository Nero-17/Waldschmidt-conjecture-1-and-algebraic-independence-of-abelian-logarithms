import Q484.JointCrystal.Entry75MarkedOrbit
import Q484.JointCrystal.Entry75ShortComparison
import Q484.JointCrystal.Entry75ShortComparisonBase
namespace Q484.JointCrystal
open NumberField Module Q484.Crystal Q484.CrystalFull IsLocalRing Q484.Height Q484.Criterion Q484.Readout
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
theorem entry75ShortComparisonOutput {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (E : WeierstrassCurve F) [E.IsElliptic] (α : AddMonoid.End E.toAffine.Point)
    (d b : ℕ) (out : entry75MarkedOutput E α d b)
    (graphPoly : Bool × Bool → MvPolynomial Bool F) (graph : represents E graphPoly α)
    (A : Matrix (Fin 2) (Fin 2) F) (lift : LiftShortAction E α A)
    {I K : Type} [LinearOrder I] [Fintype I] [Finite (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    [Field K] [CharZero K] [Algebra F K] [IsScalarTower ℚ F K] [IsAlgClosed K]
    {N : Type} [AddCommGroup N] [Module K N]
    (s : Basis (Fin 2) K N) (v : N →ₗ[K] N)
    (Bp : Matrix (Fin 2) (Fin 2) K) (det : Bp.det = 1)
    (eq : Bp⁻¹ * A.map (algebraMap F K) * Bp = (LinearMap.toMatrix s s v).transpose)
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
    (a : ℤ) (ha : a ≠ 0) (l : I → Fin 2 → K) (g : PairIndex I → K)
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I (PairIndex I) → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
    (data : CurvePhysicalInput prime place e₀ (scaledMarks (a : K) l g)
      Bp U D m) :
    entry75SumStatement F (LinearMap.toMatrix s' s' v).transpose ((((d:ℤ)+1-b):ℤ):F) (d:F) (originalMarks l g) ∧
    entry75PlainStatement F (LinearMap.toMatrix s' s' v).transpose ((((d:ℤ)+1-b):ℤ):F) (d:F) := by
  have unit : IsUnit Bp.det := by rw [det]; exact isUnit_one
  have inter : A.map (algebraMap F K) * Bp = Bp * (LinearMap.toMatrix s s v).transpose := by
    rw [← eq,← mul_assoc,← mul_assoc,Matrix.mul_nonsing_inv _ unit,one_mul]
  obtain ⟨e,f,⟨action⟩,bp⟩ := entry75ShortComparison s v A Bp det inter
  obtain ⟨ι,h₀,h₁,base⟩ := entry75ShortExtension E α graphPoly graph A lift s f action.columns
  exact out (r:=s) (s:=s) (e:=e) (f:=f) (v:=v) Bp bp ι h₀ h₁ base action.realize.1
    action.cup action.alt action.norm_target action.norm_ref basis period σ u add scal natural
    regular s' alg a ha l g planes prime place e₀ U D m hu hd data

#print axioms entry75ShortComparisonOutput
end Q484.JointCrystal
