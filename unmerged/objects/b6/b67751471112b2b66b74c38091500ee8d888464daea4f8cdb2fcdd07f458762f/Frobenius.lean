import Mathlib

namespace Q484.JointCrystal
open Module

variable {K F M N : Type*} [Field K] [CharZero K] [Field F] [Algebra F K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

theorem curve_prime_discriminant (a : ℤ) {p : ℕ} (hp : p.Prime) :
    (a : K)^2 ≠ 4 * (p : K) := by
  intro h
  have eq : a^2 = 4 * (p : ℤ) := by exact_mod_cast h
  have ev : 2 ∣ a := by
    by_contra hn
    have odd : a = 2 * (a / 2) + 1 := by omega
    have hz : a^2 = 4 * ((a / 2)^2 + a / 2) + 1 := by
      nth_rw 1 [odd]
      ring
    omega
  obtain ⟨b, hb⟩ := ev
  rw [hb] at eq
  have e : (p : ℤ) = b*b := by nlinarith
  have eb : p = b.natAbs * b.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs e
  have dv : p ∣ b.natAbs := by
    have hdiv : p ∣ b.natAbs * b.natAbs := dvd_of_eq eb
    exact (hp.dvd_mul.mp hdiv).elim id id
  have lt : b.natAbs < p := by
    have := hp.two_le
    nlinarith
  have pos : 0 < b.natAbs := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hp.ne_zero (by simpa [hz] using eb)
  exact lt.not_ge (Nat.le_of_dvd pos dv)

/-- Comparison through a common crystalline realization. The reference Frobenius
columns descend to F and the cup products of the two chosen bases are normalized. -/
structure CurveFrobenius (r : Basis (Fin 2) K M) (s : Basis (Fin 2) K N)
    (e : M ≃ₗ[K] N) (f : M →ₗ[K] M) (v : N →ₗ[K] N)
    (A : Matrix (Fin 2) (Fin 2) F) (p : ℕ) where
  crystal : Type
  reference : M → crystal
  target : N → crystal
  injective : Function.Injective target
  frob : crystal → crystal
  compare : ∀ x, target (e x) = reference x
  ref_frob : ∀ x, reference (f x) = frob (reference x)
  target_frob : ∀ y, target (v y) = frob (target y)
  columns : ∀ j, f (r j) = ∑ i, algebraMap F K (A i j) • r i
  cup : N →ₗ[K] N →ₗ[K] K
  alt : ∀ x, cup x x = 0
  norm_target : cup (s 0) (s 1) = 1
  norm_ref : cup (e (r 0)) (e (r 1)) = 1
  a : ℤ
  trace_eq : A.trace = (a : F)
  det_eq : A.det = (p : F)

set_option maxHeartbeats 1200000

theorem CurveFrobenius.spec {r : Basis (Fin 2) K M} {s : Basis (Fin 2) K N}
    {e : M ≃ₗ[K] N} {f : M →ₗ[K] M} {v : N →ₗ[K] N}
    {A : Matrix (Fin 2) (Fin 2) F} {p : ℕ}
    (h : CurveFrobenius r s e f v A p) (hp : p.Prime) :
    (∀ x, v (e x) = e (f x)) ∧
    LinearMap.toMatrix r r f = A.map (algebraMap F K) ∧
    (LinearMap.toMatrix r s e.toLinearMap).det = 1 ∧
    (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    apply h.injective
    rw [h.target_frob, h.compare, h.compare, h.ref_frob]
  · ext i j
    simp only [LinearMap.toMatrix_apply, h.columns, map_sum, map_smul,
      Finsupp.finset_sum_apply, Finsupp.smul_apply, Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, Matrix.map_apply]
    simp
  · have skew : h.cup (s 1) (s 0) = -1 := by
      have z := h.alt (s 0 + s 1)
      simp only [map_add, LinearMap.add_apply, h.alt, h.norm_target] at z
      linear_combination z
    have z := h.norm_ref
    rw [← s.sum_repr (e (r 0)), ← s.sum_repr (e (r 1))] at z
    simp only [Fin.sum_univ_two, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, h.alt, h.norm_target, skew] at z
    simp only [Matrix.det_fin_two, LinearMap.toMatrix_apply, LinearEquiv.coe_coe]
    linear_combination z
  · have t := congrArg (algebraMap F K) h.trace_eq
    have d := congrArg (algebraMap F K) h.det_eq
    simp only [Matrix.trace_fin_two, map_add, map_intCast] at t
    simp only [Matrix.det_fin_two, map_sub, map_mul, map_natCast] at d
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.map_apply, t, d]
    exact curve_prime_discriminant h.a hp

#print axioms CurveFrobenius.spec
end Q484.JointCrystal
