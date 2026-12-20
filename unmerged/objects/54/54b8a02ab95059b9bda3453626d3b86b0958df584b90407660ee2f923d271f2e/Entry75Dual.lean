import Mathlib

namespace Q484.JointCrystal
variable {G : Type*} [AddCommGroup G]

theorem entry75Dual (β δ : AddMonoid.End G) (d m : ℕ)
    (dual : ∀ P, δ (β P) = d • P)
    (diff : ∀ P, (1 - δ) ((1 - β) P) = m • P) :
    ∀ P, β (β P) - ((d : ℤ) + 1 - m) • β P + d • P = 0 := by
  intro P
  have e := diff (β P)
  change β P - β (β P) - δ (β P - β (β P)) = m • β P at e
  rw [map_sub, dual, dual] at e
  rw [sub_smul, add_smul, one_smul, natCast_zsmul, natCast_zsmul]
  calc
    _ = m • β P - (β P - β (β P) - (d • P - d • β P)) := by abel
    _ = 0 := by rw [e, sub_self]

theorem entry75DualDegree {R : Type*} [Ring R] (ρ : R →+* AddMonoid.End G)
    (dual : R →+ R) (one : dual 1 = 1) (deg : R → ℕ)
    (comp : ∀ f P, ρ (dual f) (ρ f P) = deg f • P) (b : R) :
    ∀ P, ρ b (ρ b P) - ((deg b : ℤ) + 1 - deg (1-b)) • ρ b P + deg b • P = 0 := by
  apply entry75Dual (ρ b) (ρ (dual b)) (deg b) (deg (1-b)) (comp b)
  intro P
  have eq := comp (1-b) P
  rw [map_sub, one, map_sub, map_one, map_sub, map_one] at eq
  exact eq

#print axioms entry75Dual
#print axioms entry75DualDegree
end Q484.JointCrystal
