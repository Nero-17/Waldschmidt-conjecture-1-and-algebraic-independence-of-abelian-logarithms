import Q484.Crystal.ExceptionNeroCoeffOfDiagonal
import Q484.Crystal.ExceptionNeroBackward

namespace Q484.Crystal
variable {I Ω K V : Type} [DecidableEq I] [Field K] [CharZero K]
  [AddCommGroup V] [Module K V]

/-- Extract a physical coefficient only after summing all pure powers by
the same map L. No summand must separately belong to the image. -/
theorem exceptionNeroReadCoeff (S : Submodule K V) (L : (Ω → K) →ₗ[K] V)
    (F : I → Prop) [DecidablePred F] (s : Finset I) (a b : Ω → I → K)
    (g : Ω → Matrix (Fin 2) (Fin 2) K) (A B w : Ω → K)
    {t j J : ℕ} (cnt : (s.filter F).card+j=t) (lo : j ≤ J) (hi : J ≤ t)
    (same : ∀ x i, F i → a x i = A x ∧ b x i = B x)
    (read : ∀ z : K, ∀ p q : ℕ, p+q=J-j →
      let u := fun x => g x 0 0 + z * g x 0 1
      let v := fun x => g x 1 0 + z * g x 1 1
      L ((A*u)^p*(B*v)^q*(A*u+B*v)^(t-J)*
        (∏ i ∈ s.filter (fun i => ¬ F i), fun x => a x i*u x + b x i*v x)*w) ∈ S)
    (r : ℕ) :
    L (neroCoeff (fun i x => neroRowLeft (a x) (b x) i (g x))
      (fun i x => neroRowRight (a x) (b x) i (g x)) s r * w) ∈ S := by
  refine exceptionNeroCoeffOfDiagonal (S.comap L)
    (fun i x => neroRowLeft (a x) (b x) i (g x))
    (fun i x => neroRowRight (a x) (b x) i (g x)) s w ?_ r
  intro z
  let u := fun x => g x 0 0 + z * g x 0 1
  let v := fun x => g x 1 0 + z * g x 1 1
  have ident (i : I) : (fun x => neroRowLeft (a x) (b x) i (g x)) +
      z • (fun x => neroRowRight (a x) (b x) i (g x)) =
      fun x => a x i*u x + b x i*v x := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neroRowLeft, neroRowRight, u, v]
    ring
  simp_rw [ident]
  refine exceptionNeroBackwardScalar (S.comap L) F s
    (fun i x => a x i*u x+b x i*v x) A B u v w ?_ cnt lo hi (read z)
  intro i fi
  funext x
  simp only [Pi.add_apply, Pi.mul_apply, (same x i fi).1, (same x i fi).2]

#print axioms exceptionNeroReadCoeff
end Q484.Crystal
