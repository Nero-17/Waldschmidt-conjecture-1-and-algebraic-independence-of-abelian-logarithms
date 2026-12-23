import Mathlib
namespace Q484.Height
variable {G : Type*} [AddCommGroup G] {N : ℕ}

/-- The node label is retained even when distinct labels have the same marked multiple. -/
abbrev n17Grid (R : G) (N : ℕ) := {p : Fin N × G // N • p.2 = p.1.val • R}

def n17GridEquiv (R Q : G) (h : N • Q = R) :
    (Fin N × {T : G // N • T = 0}) ≃ n17Grid R N where
  toFun p := ⟨(p.1,p.1.val • Q + p.2.val), by
    change N • (p.1.val • Q + p.2.val) = p.1.val • R
    rw [smul_add, smul_comm N p.1.val, h, p.2.property, add_zero]⟩
  invFun p := (p.val.1, ⟨p.val.2 - p.val.1.val • Q, by
    rw [smul_sub, smul_comm N p.val.1.val, h, p.property, sub_self]⟩)
  left_inv := by
    rintro ⟨a,⟨T,hT⟩⟩
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change a.val • Q + T - a.val • Q = T
      abel
  right_inv := by
    intro p
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change p.val.1.val • Q + (p.val.2 - p.val.1.val • Q) = p.val.2
      abel

theorem n17GridChange (R Q Q' : G) (h : N • Q = R) (h' : N • Q' = R)
    (a : Fin N) (T : {x : G // N • x = 0}) :
    let p := (n17GridEquiv R Q' h').symm (n17GridEquiv R Q h (a,T))
    p.1 = a ∧ p.2.val = T.val + a.val • (Q - Q') ∧ N • (Q - Q') = 0 := by
  refine ⟨rfl,?_,?_⟩
  · change a.val • Q + T.val - a.val • Q' = T.val + a.val • (Q - Q')
    rw [smul_sub]
    abel
  · rw [smul_sub,h,h',sub_self]

theorem n17GridCarry (R Q : G) (h : N • Q = R) (T : G) (a : ℕ) :
    (a + N) • Q + T - R = a • Q + T := by
  rw [add_smul,h]
  abel

def n17GridLabels {r : ℕ} (R Q : G) (h : N • Q = R)
    (basis : ((Fin r → Fin 2 → ZMod N) × (Fin (r * (r+1) / 2) → ZMod N) ×
      (Fin 2 → Fin 2 → ZMod N)) ≃ {T : G // N • T = 0}) :
    (Fin N × (Fin r → Fin 2 → ZMod N) × (Fin (r * (r+1) / 2) → ZMod N) ×
      (Fin 2 → Fin 2 → ZMod N)) ≃ n17Grid R N :=
  (Equiv.prodCongr (Equiv.refl _) basis).trans (n17GridEquiv R Q h)
end Q484.Height
