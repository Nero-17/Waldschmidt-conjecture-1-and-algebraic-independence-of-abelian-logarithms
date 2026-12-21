import JPTorSample
import JLTorDivision

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local

variable {K L : Type} [Field K] [Field L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (N : ℕ)

noncomputable def fwPointKernel : Subgroup (Over.mk s ⟶ A.variety) where
  carrier := {x | x ^ N = 1}
  one_mem' := one_pow N
  mul_mem' := by
    intro x y hx hy
    change x ^ N = 1 at hx
    change y ^ N = 1 at hy
    change (x * y) ^ N = 1
    rw [mul_pow, hx, hy, one_mul]
  inv_mem' := by
    intro x hx
    change x ^ N = 1 at hx
    change x⁻¹ ^ N = 1
    rw [inv_pow, hx, inv_one]

noncomputable def fwAdditivePointLabels :
    {t : Additive (Over.mk s ⟶ A.variety) // N • t = 0} ≃
      ↥(fwPointKernel A s N) where
  toFun t := ⟨t.val.toMul, by
    change t.val.toMul ^ N = 1
    simpa using congrArg Additive.toMul t.property⟩
  invFun t := ⟨Additive.ofMul t.val, by
    have h : t.val ^ N = 1 := t.property
    simpa using congrArg Additive.ofMul h⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {V : Type} [AddCommGroup V] (F : Type*) [Field F] [CharZero F]
    (p : V →+ Additive (Over.mk s ⟶ A.variety))
    (onto : Function.Surjective p) [Module F p.ker]
    (n : ℕ) (hn : 0 < N) (y b : V) (hb : N • b = y)

noncomputable def fwPointRow :
    ({x : V // N • x = y} × (Fin n → {t : V // N • t = 0})) ≃
      (Fin (n+1) → ↥(fwPointKernel A s N)) :=
  (fwVectorRow F p onto n N hn y b hb).trans
    (Equiv.arrowCongr (Equiv.refl _) (fwAdditivePointLabels A s N))

theorem fwPointRow_succ
    (x : {z : V // N • z = y} × (Fin n → {t : V // N • t = 0})) (i : Fin n) :
    (fwPointRow A s N F p onto n hn y b hb x i.succ).val = (p (x.2 i).val).toMul :=
  congrArg Additive.toMul (fwVectorRow_succ F p onto n N hn y b hb x i)

end Q484.Local
