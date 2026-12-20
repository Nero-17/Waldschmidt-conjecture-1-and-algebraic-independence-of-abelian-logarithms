import Mathlib
namespace Q484.Crystal
variable {K : Type} [Field K]

def neroFiveCoeff (r s : (Fin 4 → Fin 2) → K) (p : Option (Fin 4) → Fin 2) : K :=
  if p none = 0 then s (p ∘ some) else -r (p ∘ some)

theorem exceptionNeroFiveCoeff (r s : (Fin 4 → Fin 2) → K)
    (z : Option (Fin 4) → Fin 2 → K) :
    (∑ p : Option (Fin 4) → Fin 2, neroFiveCoeff r s p * ∏ i, z i (p i)) =
      z none 0 * (∑ q : Fin 4 → Fin 2, s q * ∏ i, z (some i) (q i)) -
      z none 1 * (∑ q : Fin 4 → Fin 2, r q * ∏ i, z (some i) (q i)) := by
  let e : (Fin 2 × (Fin 4 → Fin 2)) ≃ (Option (Fin 4) → Fin 2) :=
    { toFun := fun t i => Option.elim i t.1 t.2
      invFun := fun p => (p none, p ∘ some)
      left_inv := by intro t; rfl
      right_inv := by intro p; funext i; cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two]
  have he (b : Fin 2) (q : Fin 4 → Fin 2) :
      (∏ i, z i (e (b,q) i)) = z none b * ∏ i, z (some i) (q i) := by
    rw [Fintype.prod_option]
    rfl
  simp only [he,neroFiveCoeff,show ∀ b q, e (b,q) none = b from fun _ _ => rfl,
    show ∀ b q, e (b,q) ∘ some = q from fun _ _ => rfl, if_true,one_ne_zero,if_false,
    Finset.mul_sum,sub_eq_add_neg,← Finset.sum_neg_distrib]
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl fun q _ => by ring
  · exact Finset.sum_congr rfl fun q _ => by ring

#print axioms exceptionNeroFiveCoeff
end Q484.Crystal
