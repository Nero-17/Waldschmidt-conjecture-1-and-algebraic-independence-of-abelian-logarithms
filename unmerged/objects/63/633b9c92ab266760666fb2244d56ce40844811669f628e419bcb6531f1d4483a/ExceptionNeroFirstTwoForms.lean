import Q484.Crystal.ExceptionNeroFirstManyCohomology
namespace Q484.Crystal.NeroFirstCopy
open Module MulOpposite Polynomial
set_option backward.isDefEq.respectTransparency true

/-- Only the constant and the linear term are needed. Under a dilation this
projection intertwines pullback on polynomial forms with its two eigenlines. -/
theorem firstTwoForms {K H : Type} [Field K] [AddCommGroup H] [Module K H]
    (b : Basis (Fin 2) K H) (r : Module.End K H) (u : K)
    (ha : r (b 0) = u • b 0) (hb : r (b 1) = u^2 • b 1) :
    ∃ cl : K[X] →ₗ[K] H, b 0 = cl 1 ∧ b 1 = cl (-X) ∧
      ∀ P : K[X], r (cl P) = cl (P.comp (C u * X) * derivative (C u * X)) := by
  let cl : K[X] →ₗ[K] H :=
    (leval (0 : K)).smulRight (b 0) - ((leval (0 : K)).comp derivative).smulRight (b 1)
  have hc (P : K[X]) : cl P = P.eval 0 • b 0 - (derivative P).eval 0 • b 1 := rfl
  refine ⟨cl, by rw [hc]; simp, by rw [hc]; simp, ?_⟩
  intro P
  rw [hc,hc,map_sub,map_smul,map_smul,ha,hb,smul_smul,smul_smul]
  simp [derivative_comp, eval_comp, pow_two, mul_assoc, mul_left_comm, mul_comm]

#print axioms firstTwoForms
end Q484.Crystal.NeroFirstCopy
