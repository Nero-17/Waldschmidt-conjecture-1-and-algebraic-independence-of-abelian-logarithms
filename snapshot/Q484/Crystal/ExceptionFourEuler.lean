import Mathlib

namespace Q484.Crystal
open MvPolynomial
noncomputable section
variable {I K : Type} [Field K]
local notation "P" => MvPolynomial (I × Fin 2) K

def FourEulerHom (t : I → ℕ) (p : P) : Prop :=
  ∀ d ∈ p.support, ∀ i, d (i,0) + d (i,1) = t i

private theorem fourEulerSingle (x : I × Fin 2) (d : I × Fin 2 →₀ ℕ)
    (a : K) : X x * pderiv x (monomial d a) = C (d x : K) * monomial d a := by
  classical
  rw [pderiv_monomial, C_mul_monomial]
  by_cases h : d x = 0
  · simp [h]
  have le : Finsupp.single x 1 ≤ d := by
    intro y
    by_cases hy : y = x
    · subst y; simpa using Nat.one_le_iff_ne_zero.mpr h
    · simp [Finsupp.single_apply,Ne.symm hy]
  rw [show (X x : P) = monomial (Finsupp.single x 1) 1 from rfl,
    monomial_mul_monomial, add_tsub_cancel_of_le le, one_mul]
  <;> simp [mul_comm]

theorem FourEulerHom.euler {t : I → ℕ} {p : P} (h : FourEulerHom t p) (i : I) :
    X (i,0) * pderiv (i,0) p + X (i,1) * pderiv (i,1) p = (t i : K) • p := by
  classical
  rw [MvPolynomial.smul_eq_C_mul, p.as_sum]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [fourEulerSingle, fourEulerSingle, ← add_mul, ← map_add, ← Nat.cast_add, h d hd i]

variable [DecidableEq I]

def fourEulerUp (t : I → ℕ) (i : I) : I → ℕ :=
  fun k => t k + if k = i then 1 else 0

private theorem fourEulerSingleDegree (i k : I) (b : Fin 2) :
    Finsupp.single (i,b) (1 : ℕ) (k,0) + Finsupp.single (i,b) (1 : ℕ) (k,1) =
      if k = i then 1 else 0 := by
  by_cases h : k = i
  · subst k; fin_cases b <;> simp
  · simp [Finsupp.single_apply,h,Ne.symm h]

theorem FourEulerHom.mulX {t : I → ℕ} {p : P} (h : FourEulerHom t p)
    (i : I) (b : Fin 2) : FourEulerHom (fourEulerUp t i) (X (i,b) * p) := by
  intro d hd k
  have hn := mem_support_iff.mp hd
  rw [coeff_X_mul'] at hn
  split at hn
  · rename_i le
    have eq := h _ (mem_support_iff.mpr hn) k
    have hle : Finsupp.single (i,b) 1 ≤ d := by
      intro y
      by_cases hy : y = (i,b)
      · subst y; simpa using Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp le)
      · simp [Finsupp.single_apply,Ne.symm hy]
    have he := tsub_add_cancel_of_le hle
    have e₀ := DFunLike.congr_fun he (k,0)
    have e₁ := DFunLike.congr_fun he (k,1)
    simp only [Finsupp.add_apply] at e₀ e₁
    unfold fourEulerUp
    have s := fourEulerSingleDegree i k b
    omega
  · contradiction

theorem FourEulerHom.partial {t : I → ℕ} {p : P} (i : I) (b : Fin 2)
    (h : FourEulerHom (fourEulerUp t i) p) : FourEulerHom t (pderiv (i,b) p) := by
  classical
  intro d hd k
  have hn := mem_support_iff.mp hd
  rw [p.as_sum, map_sum, coeff_sum] at hn
  by_contra bad
  apply hn
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [pderiv_monomial, coeff_monomial]
  by_cases hz : m (i,b) = 0
  · simp [hz]
  have le : Finsupp.single (i,b) 1 ≤ m := by
    intro y
    by_cases hy : y = (i,b)
    · subst y; simpa using Nat.one_le_iff_ne_zero.mpr hz
    · simp [Finsupp.single_apply,Ne.symm hy]
  have neq : m - Finsupp.single (i,b) 1 ≠ d := by
    intro eq
    have he := tsub_add_cancel_of_le le
    rw [eq] at he
    have hk := h m hm k
    rw [← he, Finsupp.add_apply, Finsupp.add_apply, fourEulerUp] at hk
    have s := fourEulerSingleDegree i k b
    omega
  simp [neq,Ne.symm neq]

#print axioms FourEulerHom.euler
#print axioms FourEulerHom.mulX
#print axioms FourEulerHom.partial
end
end Q484.Crystal
