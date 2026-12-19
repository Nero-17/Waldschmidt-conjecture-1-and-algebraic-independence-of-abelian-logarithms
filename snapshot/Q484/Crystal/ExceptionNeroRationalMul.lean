import Q484.Crystal.ExceptionNeroTensorClear

open scoped TensorProduct

namespace Q484.Crystal.NeroFirstCopy

variable {S D H : Type} [Ring S] [Ring D] [Algebra ℚ D] [Ring H] [Algebra ℚ H]

/-- Additive extensions to the rationalized ring are unique. -/
theorem rationalActionUnique (e : (S ⊗[ℤ] ℚ) ≃+ D) (i : S →+* D)
    (agree : ∀ s, e (s ⊗ₜ[ℤ] (1 : ℚ)) = i s)
    (f g : D →+ H) (h : ∀ s, f (i s) = g (i s)) : f = g := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨n, hn, s, hs⟩ := integral_tensor_clear (e.symm x)
  have he : i s = n • x := by
    rw [← agree, hs, map_nsmul, e.apply_symm_apply]
  have eq := h s
  rw [he, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ,
    ← Nat.cast_smul_eq_nsmul ℚ] at eq
  have inv := congrArg (fun a : H => (n : ℚ)⁻¹ • a) eq
  simpa only [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0)] using inv

/-- Clear denominators in each argument of the contravariant action. -/
theorem rationalMul (e : (S ⊗[ℤ] ℚ) ≃+ D) (i : S →+* D)
    (agree : ∀ s, e (s ⊗ₜ[ℤ] (1 : ℚ)) = i s)
    (f : D →+ H) (h : ∀ s t, f (i (s * t)) = f (i t) * f (i s)) :
    ∀ x y, f (x * y) = f y * f x := by
  intro x y
  let left : D →+ H :=
    { toFun := fun z => f (z * y)
      map_zero' := by simp
      map_add' := by intros; rw [add_mul, map_add] }
  let right : D →+ H :=
    { toFun := fun z => f y * f z
      map_zero' := by simp
      map_add' := by intros; rw [map_add, mul_add] }
  suffices left = right from DFunLike.congr_fun this x
  apply rationalActionUnique e i agree
  intro s
  let l : D →+ H :=
    { toFun := fun z => f (i s * z)
      map_zero' := by simp
      map_add' := by intros; rw [mul_add, map_add] }
  let r : D →+ H :=
    { toFun := fun z => f z * f (i s)
      map_zero' := by simp
      map_add' := by intros; rw [map_add, add_mul] }
  suffices l = r from DFunLike.congr_fun this y
  apply rationalActionUnique e i agree
  intro t
  change f (i s * i t) = f (i t) * f (i s)
  rw [← map_mul, h]

#print axioms rationalActionUnique
#print axioms rationalMul

end Q484.Crystal.NeroFirstCopy
