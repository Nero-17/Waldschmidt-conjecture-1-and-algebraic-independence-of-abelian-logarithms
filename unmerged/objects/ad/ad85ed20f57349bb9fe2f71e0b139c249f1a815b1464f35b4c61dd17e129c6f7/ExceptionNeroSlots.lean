import Q484.Crystal.ExceptionFourIntegralSlots
namespace Q484.Crystal
open Q484.CrystalFull MvPolynomial
open scoped Matrix
variable {ι K : Type} [Field K] [CharZero K]

theorem exceptionNeroSlots (s : ι → K) (hs : ∀ i, (s i)^2 = -3) (r : ι → ℕ) :
    ∃ P Q : ι → Matrix (Fin 5) (Fin 5) K,
      (∀ i, P i * Q i = 1) ∧ (∀ i, Q i * P i = 1) ∧ (∀ i, (P i).det ≠ 0) ∧ ∀ e : ι,
    ∃ z : Fin 4 × Fin 3 → ℤ,
      let v := fun i => (3 : K)^(r e+1) * (z i : K)
      let T := fourCayleyFrames (s e) v
      let p := fun i => (T i 0 0, T i 0 1)
      let q := fun i => (T i 1 0, T i 1 1)
      P e = (exceptionFourMatrix p q).transpose ∧ fourCayleyValid v ∧ (∀ i, (T i).det = 1) ∧
      aeval (entries T) (exceptionFourPolynomial K) ≠ 0 ∧
      (exceptionFourMatrix p q).det ≠ 0 ∧
      (∀ i, ∃ m a b c d : ℤ, 0 < m ∧ ¬ (3 : ℤ) ∣ m ∧
        (3 : ℤ)^(r e+1) ∣ m-1 ∧ (3 : ℤ)^(r e+1) ∣ a-1 ∧
        (3 : ℤ)^(r e+1) ∣ b ∧ (3 : ℤ)^(r e+1) ∣ c ∧ (3 : ℤ)^(r e+1) ∣ d ∧
        a^2 + 3*b^2 + c^2 + 3*d^2 = m^2 ∧
        (m : K) • T i =
          !![(a:K)+s e*(b:K), (c:K)+s e*(d:K); -(c:K)+s e*(d:K), (a:K)-s e*(b:K)]) ∧
      ∀ (R : Type) [CommRing R] [Algebra K R] (x y : R) (n : ℕ), Even n →
        Submodule.span K {w : R | ∃ a b : ℕ, a+b=n ∧ x^a*y^b=w} ≤
          Submodule.span K (exceptionFourWords (Set.range (exceptionFourProducts x y p q))
            (exceptionFourWords (Set.range (exceptionFourFinitePairs K x y)) {1}
              (n%4/2)) (n/4)) := by
  classical
  choose z h using fun e => exceptionFourIntegralSlots (s e) (hs e) (r e)
  let T := fun e => fourCayleyFrames (s e)
    (fun j => (3 : K)^(r e+1) * (z e j : K))
  let P := fun e => (exceptionFourMatrix
    (fun i => (T e i 0 0, T e i 0 1))
    (fun i => (T e i 1 0, T e i 1 1))).transpose
  have hu : ∀ e, IsUnit (P e).det := by
    intro e
    unfold P
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (h e).2.2.2.1
  exact ⟨P, fun e => (P e)⁻¹, fun e => Matrix.mul_nonsing_inv _ (hu e),
    fun e => Matrix.nonsing_inv_mul _ (hu e), fun e => (hu e).ne_zero,
    fun e => ⟨z e, rfl, h e⟩⟩

#print axioms exceptionNeroSlots
end Q484.Crystal
