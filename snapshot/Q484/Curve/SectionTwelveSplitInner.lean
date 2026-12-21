import Mathlib
namespace Q484.Curve
open Matrix
variable {F : Type*} [Field F] {n : ℕ} [NeZero n]
set_option maxHeartbeats 1600000

theorem splitMatrixInner (f : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin n) (Fin n) F) :
    ∃ P : (Matrix (Fin n) (Fin n) F)ˣ, ∀ X, f X * P.val = P.val * X := by
  have h : f (single 0 0 1) ≠ 0 := by
    intro hz
    have he : (single (0 : Fin n) (0 : Fin n) (1 : F)) = 0 :=
      f.injective (hz.trans (map_zero f).symm)
    simpa using congrArg (fun X : Matrix (Fin n) (Fin n) F => X 0 0) he
  obtain ⟨l,k,hk⟩ : ∃ l k, f (single 0 0 1) l k ≠ 0 := by
    by_contra! hh
    exact h (Matrix.ext hh)
  let P := Matrix.of fun i j => f (single j 0 1) i k
  let Q := Matrix.of fun i j => f (single 0 i 1) l j
  let c := f (single 0 0 1) l k
  have inv : (c⁻¹ • Q) * P = 1 := by
    rw [Matrix.smul_mul]
    ext i j
    change c⁻¹ * (f (single 0 i 1) * f (single j 0 1)) l k = _
    rw [← map_mul]
    by_cases hij : i = j
    · subst j
      rw [Matrix.single_mul_single_same,one_mul,Matrix.one_apply_eq]
      exact inv_mul_cancel₀ hk
    rw [Matrix.single_mul_single_of_ne _ _ _ _ hij,map_zero,Matrix.zero_apply,mul_zero,
      Matrix.one_apply_ne hij]
  refine ⟨⟨P,c⁻¹ • Q,mul_eq_one_comm.mp inv,inv⟩,?_⟩
  intro X
  change f X * P = P * X
  have hs (i j : Fin n) (a : F) : f (single i j a) * P = P * single i j a := by
    ext r t
    change (f (single i j a) * f (single t 0 1)) r k = _
    rw [← map_mul]
    by_cases hj : j = t
    · subst t
      rw [Matrix.single_mul_single_same,mul_one,Matrix.mul_single_apply_same]
      have hsm : single i (0 : Fin n) a = a • single i 0 (1 : F) := by simp [Matrix.smul_single]
      rw [hsm,map_smul,Matrix.smul_apply,smul_eq_mul,mul_comm]
      rfl
    rw [Matrix.single_mul_single_of_ne _ _ _ _ hj,map_zero,Matrix.zero_apply,
      Matrix.mul_single_apply_of_ne _ _ _ _ _ (Ne.symm hj)]
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum,Matrix.sum_mul,Matrix.mul_sum,hs]

end Q484.Curve
