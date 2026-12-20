import Q484.JointCrystal.Entry75OrbitReference
import Q484.JointCrystal.Entry75PrimeGeometry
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

open scoped Classical
variable {k κ : Type*} [Field k] [Field κ] [Fintype k] [Algebra k κ]

set_option maxHeartbeats 2800000
theorem entry75PrimeOrbit (prime : ℕ) [Fact prime.Prime] [CharP κ prime]
    (S : WeierstrassCurve.Affine k) [S.IsElliptic] [Nontrivial (S.baseChange κ).toAffine.Point]
    (card : Fintype.card k = prime ^ 1) [IsAlgClosed K] [IsAlgClosed F] [DecidableEq F]

    (Bp : Matrix (Fin 2) (Fin 2) K) (bp : Bp = (L).transpose)
    (E : WeierstrassCurve F) [E.IsElliptic] (α : AddMonoid.End E.toAffine.Point)
    (lift : LiftShortAction E α A)
    (ι : transportH1 E →ₛₗ[algebraMap F K] M)
    (h₀ : r 0 = ι ((traceTransportBasis E.toAffine).equiv (1,0)))
    (h₁ : r 1 = ι ((traceTransportBasis E.toAffine).equiv (-(E.b₂/12),1)))
    (base : ∀ [DecidableEq E.toAffine.FunctionField] (atlas : TraceAtlas E.toAffine)
      (pull : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
      (G : Module.End F (transportH1 E)), tracePullEval atlas α pull →
      transportCohomRealizes E E pull G → ∀ x, f (ι x) = ι (G x)) (comm : ∀ x, v (e x) = e (f x))
    (cup : N →ₗ[K] N →ₗ[K] K) (alt : ∀ x, cup x x = 0)
    (hs : cup (s 0) (s 1) = 1) (hr : cup (e (r 0)) (e (r 1)) = 1)
    (red : E.toAffine.Point →+ (S.baseChange κ).toAffine.Point) (surj : Function.Surjective red)
    (commRed : ∀ P, red (α P) = (pointFrob prime 1 S (residuePower_fixed_of_card (K:=κ) prime 1 card)) (red P)) (ns : ∀ n : ℤ, ∃ x, (pointFrob prime 1 S (residuePower_fixed_of_card (K:=κ) prime 1 card)) x ≠ n • x)
    (δ : AddMonoid.End (S.baseChange κ).toAffine.Point) (dual : ∀ P, δ ((pointFrob prime 1 S (residuePower_fixed_of_card (K:=κ) prime 1 card)) P) = prime • P)
    (diff : ∀ P, (1 - δ) ((1 - (pointFrob prime 1 S (residuePower_fixed_of_card (K:=κ) prime 1 card))) P) = Nat.card (entry75FixedKernel (pointFrob prime 1 S (residuePower_fixed_of_card (K:=κ) prime 1 card))) • P)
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
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
    (data : CurvePhysicalInput prime place e₀ (scaledMarks (a : K) l g)
      Bp U D m) :
    entry75SumStatement F (LinearMap.toMatrix s' s' v).transpose ((((prime:ℤ)+1-Nat.card S.Point):ℤ):F) (prime:F) (originalMarks l g) ∧
    entry75PlainStatement F (LinearMap.toMatrix s' s' v).transpose ((((prime:ℤ)+1-Nat.card S.Point):ℤ):F) (prime:F) := by
  rw [entry75PrimeGeometry prime 1 S card κ] at diff
  exact entry75OrbitReference Bp bp E α lift ι h₀ h₁ base comm cup alt hs hr
    (pointFrob prime 1 S (residuePower_fixed_of_card (K:=κ) prime 1 card))
    red surj commRed ns δ prime (Nat.card S.Point) dual diff basis period σ u add scal natural regular
    s' alg a ha l g planes prime place e₀ U D m hu hd data

#print axioms entry75PrimeOrbit
end Q484.JointCrystal
