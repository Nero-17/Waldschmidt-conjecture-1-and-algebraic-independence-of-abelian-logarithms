import Mathlib

namespace Q484.JointCrystal
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

theorem entry75QuadPoints (a : AddMonoid.End G) (t : ℤ) (d : ℕ)
    (h : ∀ P, a (a P) - t • a P + d • P = 0) (P : G) :
    (a - (t-1) • 1) (a P) = (a - (d : ℤ) • 1) P := by
  change a (a P) - (t-1) • a P = a P - (d : ℤ) • P
  rw [sub_smul, one_smul, natCast_zsmul]
  calc
    _ = (a (a P) - t • a P + d • P) + (a P - d • P) := by abel
    _ = _ := by rw [h, zero_add]

theorem entry75QuadSpecialize (S : Subring (AddMonoid.End G))
    (a : AddMonoid.End G) (ha : a ∈ S) (b : AddMonoid.End H) (red : G →+ H)
    (comm : ∀ P, red (a P) = b (red P))
    (faithful : ∀ f ∈ S, (∀ P, red (f P) = 0) → f = 0)
    (t : ℤ) (d : ℕ) (h : ∀ P, b (b P) - t • b P + d • P = 0) :
    ∀ P, a (a P) - t • a P + d • P = 0 := by
  have hz : a * a - t • a + d • (1 : AddMonoid.End G) = 0 := by
    apply faithful
    · exact S.add_mem (S.sub_mem (S.mul_mem ha ha) (S.zsmul_mem ha t))
        (S.nsmul_mem S.one_mem d)
    · intro P
      change red (a (a P) - t • a P + d • P) = 0
      rw [map_add, map_sub, map_zsmul, map_nsmul, comm, comm, h]
  intro P
  exact DFunLike.congr_fun hz P

theorem entry75QuadFaithful {R : Type*} [Ring R]
    (lift : R →+* AddMonoid.End G) (sp : R →+* AddMonoid.End H)
    (inj : Function.Injective sp) (a : R) (t : ℤ) (d : ℕ)
    (h : ∀ P, sp a (sp a P) - t • sp a P + d • P = 0) :
    ∀ P, lift a (lift a P) - t • lift a P + d • P = 0 := by
  have hz : a * a - t • a + d • (1 : R) = 0 := by
    apply inj
    rw [map_add, map_sub, map_mul, map_zsmul, map_nsmul, map_one, map_zero]
    exact AddMonoidHom.ext h
  have eq := congrArg lift hz
  rw [map_add, map_sub, map_mul, map_zsmul, map_nsmul, map_one, map_zero] at eq
  intro P
  exact DFunLike.congr_fun eq P

#print axioms entry75QuadPoints
#print axioms entry75QuadSpecialize
#print axioms entry75QuadFaithful
end Q484.JointCrystal
