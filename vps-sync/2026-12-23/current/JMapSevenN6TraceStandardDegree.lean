import Q484.Projection.DegreeFraction
import Q484.Arch.TraceBasis

namespace Q484.Projection
open MvPolynomial
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

private theorem n6PolynomialNormal (k I : Type*) [Field k] :
    IsIntegrallyClosed (MvPolynomial I k) :=
  UniqueFactorizationMonoid.instIsIntegrallyClosed

set_option backward.isDefEq.respectTransparency false

variable {F σ : Type*} [Field F] [DecidableEq σ]
local notation "𝓡" => MvPolynomial σ F
local notation "𝓚" => FractionRing 𝓡
local notation "𝓮" => (algebraMap 𝓡 𝓚)

theorem n6DegreeStandard (j : σ) (f q : 𝓡) (D : ℕ)
    (h : 𝓮 f = 𝓮 (X j) ^ D * aeval (chartVar F j) q) :
    f.totalDegree ≤ D := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨n, p, hp, hpq, _⟩ := chartClear j q
  have he : X j ^ n * f = X j ^ D * p := by
    apply IsFractionRing.injective 𝓡 𝓚
    rw [map_mul, map_mul, map_pow, map_pow, h, hpq, mul_left_comm]
  have hd := totalDegree_mul (X j ^ D : 𝓡) p
  rw [← he, totalDegree_mul_of_isDomain (pow_ne_zero n (X_ne_zero j)) hf,
    totalDegree_X_pow, totalDegree_X_pow] at hd
  omega

variable {L : Type*} [Field L] [Algebra (FractionRing (MvPolynomial σ F)) L] [FiniteDimensional (FractionRing (MvPolynomial σ F)) L]

private theorem n6TraceEntry (j : σ) (m n : ℕ) (y x : L) (f : 𝓡)
    (hy : ChartIntegral 𝓮 y) (hx : ChartIntegral 𝓮 x)
    (hy' : ChartIntegral (aeval (R := F) (chartVar F j)).toRingHom
      ((𝓮 (X j))⁻¹ ^ m • y))
    (hx' : ChartIntegral (aeval (R := F) (chartVar F j)).toRingHom
      ((𝓮 (X j))⁻¹ ^ n • x))
    (hf : 𝓮 f = Algebra.trace 𝓚 L (y * x)) :
    f.totalDegree ≤ m + n := by
  haveI : IsIntegrallyClosed (MvPolynomial σ F) := n6PolynomialNormal F σ
  obtain ⟨p, q, hp, hq⟩ := traceTwoCharts_mul 𝓮
    (aeval (R := F) (chartVar F j)).toRingHom (chartFraction_standard (σ := σ) F)
    (chartFraction_aeval F j) (𝓮 (X j))⁻¹ m n y x hy hx hy' hx'
  have hz : 𝓮 (X j) ≠ 0 := (map_ne_zero_iff 𝓮 (IsFractionRing.injective 𝓡 𝓚)).mpr (X_ne_zero j)
  apply n6DegreeStandard j f q
  rw [hf, ← hp]
  change 𝓮 p = 𝓮 (X j) ^ (m + n) * (aeval (R := F) (chartVar F j)).toRingHom q
  rw [← hq, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero (m + n) hz)]

variable {B ι : Type*} [CommRing B] [IsDomain B] [Algebra (MvPolynomial σ F) B] [Module.Finite (MvPolynomial σ F) B]
    [Algebra B L] [IsFractionRing B L] [Algebra (MvPolynomial σ F) L]
    [IsScalarTower (MvPolynomial σ F) B L] [IsScalarTower (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) L] [Fintype ι]

theorem n6TraceStandardDegree (b : Module.Basis ι 𝓚 L) (lift : ι → B)
    (hb : ∀ i, algebraMap B L (lift i) = b i) (x : B)
    (A : Matrix ι ι 𝓡) (v : ι → 𝓡)
    (hA : (𝓮).mapMatrix A = Algebra.traceMatrix 𝓚 b)
    (hv : ∀ i, 𝓮 (v i) = Algebra.trace 𝓚 L (b i * algebraMap B L x))
    (a M : ℕ) (chart : Nonempty σ → ∃ j : σ,
      (∀ i, ChartIntegral (aeval (R := F) (chartVar F j)).toRingHom
        ((𝓮 (X j))⁻¹ ^ a • b i)) ∧
      ChartIntegral (aeval (R := F) (chartVar F j)).toRingHom
        ((𝓮 (X j))⁻¹ ^ M • algebraMap B L x)) :
    (∀ i k, (A i k).totalDegree ≤ 2 * a) ∧
    (∀ i, (v i).totalDegree ≤ M + a) := by
  cases isEmpty_or_nonempty σ with
  | inl hempty =>
    letI : IsEmpty σ := hempty
    have hc (f : 𝓡) : f.totalDegree = 0 := by rw [f.eq_C_of_isEmpty, totalDegree_C]
    exact ⟨fun i k => (hc (A i k)).le.trans (Nat.zero_le _), fun i => (hc (v i)).le.trans (Nat.zero_le _)⟩
  | inr hs =>
    obtain ⟨j, hj, hx⟩ := chart hs
    have reg (z : B) : ChartIntegral 𝓮 (algebraMap B L z) := by
      unfold ChartIntegral
      rw [← IsScalarTower.algebraMap_eq 𝓡 𝓚 L]
      exact (Algebra.IsIntegral.isIntegral (R := 𝓡) z).map (IsScalarTower.toAlgHom 𝓡 B L)
    have bi (i : ι) : ChartIntegral 𝓮 (b i) := by rw [← hb i]; exact reg _
    constructor
    · intro i k
      have ha : 𝓮 (A i k) = Algebra.trace 𝓚 L (b i * b k) := by
        change (𝓮).mapMatrix A i k = _
        rw [hA, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
      rw [two_mul]
      exact n6TraceEntry j a a _ _ _ (bi i) (bi k) (hj i) (hj k) ha
    · intro i
      rw [Nat.add_comm M a]
      exact n6TraceEntry j a M _ _ _ (bi i) (reg x) (hj i) hx (hv i)

#print axioms n6TraceStandardDegree
end
end Q484.Projection
