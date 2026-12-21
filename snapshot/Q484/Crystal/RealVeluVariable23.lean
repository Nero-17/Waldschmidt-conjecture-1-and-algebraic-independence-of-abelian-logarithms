import Mathlib

namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve

theorem firstDeuringRealVeluVariable23 {k : Type*} [Field k]
    (a b c d e S : k) (ha : a ≠ 0) (hc : c ≠ 0) (rel : c ^ 2 = a ^ 3) :
    ∃ v : VariableChange k, (v.u : k) = c / a ∧
      (v.u : k) ^ 2 = a ∧ (v.u : k) ^ 3 = c ∧
      (∀ w : k, w ^ 2 = a → w ^ 3 = c → w = (v.u : k)) ∧
      ∀ x y : k, (v.u : k) ^ 2 * x + v.r = a * x + (b - S) ∧
        (v.u : k) ^ 3 * y + (v.u : k) ^ 2 * v.s * x + v.t =
          c * y + d * x + e := by
  let v : VariableChange k := ⟨Units.mk0 (c / a) (div_ne_zero hc ha), b - S, d / a, e⟩
  have hu : (v.u : k) = c / a := rfl
  have h2 : (v.u : k) ^ 2 = a := by
    rw [hu, div_pow, rel, div_eq_iff (pow_ne_zero 2 ha)]
    ring
  have h3 : (v.u : k) ^ 3 = c := by
    rw [pow_succ, h2, hu]
    field_simp
  refine ⟨v, hu, h2, h3, ?_, ?_⟩
  · intro w hw hw'
    rw [hu, eq_div_iff ha, ← hw, ← hw']
    ring
  · intro x y
    rw [h2, h3]
    have hs : a * v.s = d := by
      change a * (d / a) = d
      field_simp
    rw [hs]
    exact ⟨rfl, rfl⟩

#print axioms firstDeuringRealVeluVariable23
end Q484.Crystal.NeroFirstCopy
