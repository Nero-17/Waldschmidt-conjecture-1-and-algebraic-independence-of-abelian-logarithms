import Mathlib
namespace Q484.Curve
open Matrix
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {n a b : ℕ} [NeZero n]
set_option maxHeartbeats 1600000

theorem splitRight (X : V →ₗ[F] Matrix (Fin n) (Fin a) F)
    (Y : V →ₗ[F] Matrix (Fin n) (Fin b) F)
    (onto : Function.Surjective X) (ker : ∀ x, X x = 0 → Y x = 0)
    (act : ∀ (M : Matrix (Fin n) (Fin n) F) x, ∃ y, X y = M * X x ∧ Y y = M * Y x) :
    ∃ Q : Matrix (Fin a) (Fin b) F, ∀ x, Y x = X x * Q := by
  choose v hv using fun j : Fin a => onto (single 0 j 1)
  refine ⟨Matrix.of fun j k => Y (v j) 0 k,?_⟩
  intro x
  ext i k
  obtain ⟨y,hy,hy'⟩ := act (single 0 i 1) x
  have he : X (y - ∑ j, X x i j • v j) = 0 := by
    rw [map_sub,sub_eq_zero,hy,map_sum]
    ext r c
    by_cases hr : r = 0
    · subst r
      simp [Matrix.sum_apply,hv,Matrix.single_apply]
    · simp [Matrix.sum_apply,hv,Matrix.single_apply,Ne.symm hr,Matrix.mul_apply]
  have hh := ker _ he
  rw [map_sub,sub_eq_zero,hy',map_sum] at hh
  rw [Matrix.mul_apply]
  simpa only [Matrix.single_mul_apply_same,one_mul,Matrix.sum_apply,map_smul,
    Matrix.smul_apply,smul_eq_mul,Matrix.of_apply] using
    congrArg (fun M : Matrix (Fin n) (Fin b) F => M 0 k) hh

theorem splitRightCancel (Q : Matrix (Fin a) (Fin b) F) (R : Matrix (Fin b) (Fin a) F)
    (h : ∀ X : Matrix (Fin n) (Fin a) F, X * Q * R = X) : Q * R = 1 := by
  ext i j
  have he := h (single 0 i 1)
  rw [Matrix.mul_assoc] at he
  simpa [Matrix.single_apply,Matrix.one_apply,eq_comm] using
    congrArg (fun M : Matrix (Fin n) (Fin a) F => M 0 j) he

end Q484.Curve
