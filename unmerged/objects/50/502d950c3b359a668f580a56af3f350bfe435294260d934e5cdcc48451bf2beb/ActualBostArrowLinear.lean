import Q484.HeightFull.ActualArrowDescendBase
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Polynomial
open Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
variable {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero L]
  {A : AbelianVariety K} {E F : VectorExtension A}

theorem actualBostArrowLinear (u : ActualArrowOver E F L)
    {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L))
    (x : L → (T ⟶ E.total)) (hx : ∀ a b, x (a+b) = x a * x b)
    (p : Fin F.degree → L[X])
    (coord : (T ⟶ F.total) → Fin F.degree → L)
    (add : ∀ a b, coord (u.app s (x a) * u.app s (x b)) =
      coord (u.app s (x a)) + coord (u.app s (x b)))
    (rep : ∀ a i, (p i).eval a = coord (u.app s (x a)) i) :
    ∀ i, p i = C (coord (u.app s (x 1)) i) * X := by
  intro i
  have mul (n : ℕ) : coord (u.app s (x (n : L))) i =
      (n : L) * coord (u.app s (x 1)) i := by
    induction n with
    | zero =>
      have h := congrFun (add 0 0) i
      rw [← u.mul, ← hx, zero_add, Pi.add_apply] at h
      rw [Nat.cast_zero, zero_mul]
      exact (add_left_cancel (show coord (u.app s (x 0)) i + coord (u.app s (x 0)) i =
        coord (u.app s (x 0)) i + 0 by rw [← h, add_zero]))
    | succ n ih =>
      rw [Nat.cast_succ, hx, u.mul, add, Pi.add_apply, ih, add_mul, one_mul]
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective (Nat.cast_injective (R := L)))
  rintro _ ⟨n,rfl⟩
  change (p i).eval (n : L) = _
  rw [rep, mul, eval_mul, eval_C, eval_X, mul_comm]

#print axioms actualBostArrowLinear
end Q484.HeightFull
