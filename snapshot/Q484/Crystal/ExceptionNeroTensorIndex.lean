import Mathlib
namespace Q484.Crystal.NeroFirstCopy
open scoped TensorProduct
noncomputable section
variable {S T : Type} [AddCommGroup S] [AddCommGroup T]

def tensorDivide (f : S →+ T) (n : ℕ) : (S ⊗[ℤ] ℚ) →ₗ[ℤ] (T ⊗[ℤ] ℚ) :=
  TensorProduct.map f.toIntLinearMap
    ((LinearMap.mul ℚ ℚ (1 / (n : ℚ))).restrictScalars ℤ)

theorem tensorDivide_inverse (f : S →+ T) (g : T →+ S)
    (n : ℕ) (hn : n ≠ 0) (h : ∀ s, g (f s) = n • n • s)
    (x : S ⊗[ℤ] ℚ) : tensorDivide g n (tensorDivide f n x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul s q =>
    change (g (f s)) ⊗ₜ[ℤ] ((1 / (n : ℚ)) * ((1 / (n : ℚ)) * q)) = _
    rw [h, ← Nat.cast_smul_eq_nsmul ℤ n s, ← Nat.cast_smul_eq_nsmul ℤ n,
      TensorProduct.smul_tmul, TensorProduct.smul_tmul]
    have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    congr 1
    simp only [zsmul_eq_mul, Int.cast_natCast]
    field_simp

def tensorIndex (f : S →+ T) (g : T →+ S) (n : ℕ) (hn : n ≠ 0)
    (h : ∀ s, g (f s) = n • n • s) (j : ∀ t, f (g t) = n • n • t) :
    (S ⊗[ℤ] ℚ) ≃+ (T ⊗[ℤ] ℚ) where
  toFun := tensorDivide f n
  invFun := tensorDivide g n
  left_inv := tensorDivide_inverse f g n hn h
  right_inv := tensorDivide_inverse g f n hn j
  map_add' := map_add _

#print axioms tensorIndex
end
end Q484.Crystal.NeroFirstCopy
