import JKFullLabels
import JLShiftSplit

namespace Q484.Local

variable {V G : Type} [AddCommGroup V] [AddCommGroup G]

noncomputable def fwAddMark (N : ℕ) (y b : V) (hb : N • b = y) :
    {x : V // N • x = y} ≃ {t : V // N • t = 0} where
  toFun x := ⟨x.val - b, by rw [smul_sub, x.property, hb, sub_self]⟩
  invFun t := ⟨t.val + b, by rw [smul_add, t.property, hb, zero_add]⟩
  left_inv x := Subtype.ext (sub_add_cancel x.val b)
  right_inv t := Subtype.ext (add_sub_cancel_right t.val b)

noncomputable def fwMarkedTuple (n N : ℕ) (y b : V) (hb : N • b = y) :
    ({x : V // N • x = y} × (Fin n → {t : V // N • t = 0})) ≃
      (Fin (n+1) → {t : V // N • t = 0}) where
  toFun x := Fin.cons (α := fun _ : Fin (n+1) => {t : V // N • t = 0})
    (fwAddMark N y b hb x.1) x.2
  invFun u := ((fwAddMark N y b hb).symm (u 0), fun i => u i.succ)
  left_inv x := by
    apply Prod.ext
    · exact (fwAddMark N y b hb).symm_apply_apply x.1
    · funext i
      simp
  right_inv u := by
    funext i
    cases i using Fin.cases with
    | zero => exact (fwAddMark N y b hb).apply_symm_apply (u 0)
    | succ j => simp

variable (F : Type*) [Field F] [CharZero F] (p : V →+ G)
    (onto : Function.Surjective p) [Module F p.ker]
    (n N : ℕ) (hn : 0 < N) (y b : V) (hb : N • b = y)

noncomputable def fwVectorRow :
    ({x : V // N • x = y} × (Fin n → {t : V // N • t = 0})) ≃
      (Fin (n+1) → {t : G // N • t = 0}) :=
  (fwMarkedTuple n N y b hb).trans (Equiv.arrowCongr (Equiv.refl _)
    (Q484.JointCrystal.vectorTorsionEquiv F p onto N hn))

variable (x : {z : V // N • z = y} × (Fin n → {t : V // N • t = 0}))
theorem fwVectorRow_zero :
    (fwVectorRow F p onto n N hn y b hb x 0).val = p x.1.val - p b :=
  map_sub p x.1.val b

theorem fwVectorRow_succ (i : Fin n) :
    (fwVectorRow F p onto n N hn y b hb x i.succ).val = p (x.2 i).val := by
  change p (fwMarkedTuple n N y b hb x i.succ).val = _
  simp [fwMarkedTuple]

end Q484.Local
