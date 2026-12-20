import Q484.CrystalFull.Deuring72VeluPoints

namespace Q484.Crystal.NeroFirstCopy

theorem firstPeriodMarkChange {k : Type*} [Field k]
    (a b c d e A B C D E : k) (ha : a ≠ 0) (hc : c ≠ 0)
    (hA : A ≠ 0) (hC : C ≠ 0) (h : c^2 = a^3) (H : C^2 = A^3) :
    ∃ u r s t : k, u ≠ 0 ∧ ∀ x y z w : k,
      a*x+b = A*z+B → c*y+d*x+e = C*w+D*z+E →
      z = u^2*x+r ∧ w = u^3*y+s*x+t := by
  let u := (c/C)/(a/A)
  have hu : u^2 = a/A := by
    unfold u
    rw [div_pow, div_pow, h, H, ← div_pow, pow_succ]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (div_ne_zero ha hA))
  have hv : u^3 = c/C := by
    rw [pow_succ,hu]
    exact mul_div_cancel₀ _ (div_ne_zero ha hA)
  refine ⟨u,(b-B)/A,(d-D*(a/A))/C,(e-D*((b-B)/A)-E)/C,
    div_ne_zero (div_ne_zero hc hC) (div_ne_zero ha hA),?_⟩
  intro x y z w hx hy
  rw [hu,hv]
  have hz : z = a/A*x+(b-B)/A := by
    apply mul_left_cancel₀ hA
    rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hA,mul_div_cancel₀ _ hA]
    linear_combination -hx
  refine ⟨hz,?_⟩
  rw [hz] at hy
  apply mul_left_cancel₀ hC
  rw [mul_add,mul_add,← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hC,
    mul_div_cancel₀ _ hC,mul_div_cancel₀ _ hC]
  linear_combination -hy

#print axioms firstPeriodMarkChange
end Q484.Crystal.NeroFirstCopy
