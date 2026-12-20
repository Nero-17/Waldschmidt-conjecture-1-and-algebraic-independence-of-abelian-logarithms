import Mathlib

namespace Q484.JCMRelabel

variable {G : Type*} [AddCommGroup G] {n : ℕ} {P Q R : G}

theorem shift_killed (hP : n • P = R) (hQ : n • Q = R) (a : ℕ) :
    n • (a • (P - Q)) = 0 := by
  rw [smul_comm n a, smul_sub, hP, hQ, sub_self, smul_zero]

def relabel (hP : n • P = R) (hQ : n • Q = R) :
    (Fin n × {T : G // n • T = 0}) ≃ (Fin n × {T : G // n • T = 0}) where
  toFun x := (x.1, ⟨x.2.val + x.1.val • (P - Q), by
    rw [smul_add, x.2.property, shift_killed hP hQ, add_zero]⟩)
  invFun x := (x.1, ⟨x.2.val - x.1.val • (P - Q), by
    rw [smul_sub, x.2.property, shift_killed hP hQ, sub_zero]⟩)
  left_inv x := by
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    exact add_sub_cancel_right _ _
  right_inv x := by
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    exact sub_add_cancel _ _

theorem eval_relabel (hP : n • P = R) (hQ : n • Q = R)
    (x : Fin n × {T : G // n • T = 0}) :
    (relabel hP hQ x).1.val • Q + (relabel hP hQ x).2.val =
      x.1.val • P + x.2.val := by
  change x.1.val • Q + (x.2.val + x.1.val • (P - Q)) = _
  rw [smul_sub]
  abel

theorem relabel_zero (hP : n • P = R) (hQ : n • Q = R)
    (a : Fin n) (ha : a.val = 0) (T : {t : G // n • t = 0}) :
    relabel hP hQ (a, T) = (a, T) := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Subtype.ext
  change T.val + a.val • (P - Q) = T.val
  rw [ha, zero_smul, add_zero]

end Q484.JCMRelabel
