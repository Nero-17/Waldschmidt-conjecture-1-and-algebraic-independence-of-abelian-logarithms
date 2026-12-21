import Mathlib

namespace Q484.CrystalFull
open MvPowerSeries

theorem jet_defect_zero {I σ F : Type*} [Field F] [CharZero F]
    (g : I → MvPowerSeries (Option σ) F) (s : σ → I → Finset I)
    (A : σ → I → I → MvPowerSeries (Option σ) F)
    (initial : ∀ i n, coeff (Finsupp.single none n) (g i) = 0)
    (flow : ∀ j i, pderiv (some j) (g i) = ∑ k ∈ s j i, A j i k * g k) :
    ∀ i, g i = 0 := by
  classical
  have vanish (n : ℕ) (d : Option σ →₀ ℕ) (hd : d.degree = n) (i : I) :
      coeff d (g i) = 0 := by
    induction n using Nat.strong_induction_on generalizing d i with
    | ind n ih =>
      by_cases h : ∀ j, d (some j) = 0
      · have e : d = Finsupp.single none (d none) := by
          ext j
          cases j <;> simp [h]
        rw [e]
        exact initial i _
      push Not at h
      obtain ⟨j,hj⟩ := h
      have le : Finsupp.single (some j) 1 ≤ d := by
        intro t
        by_cases ht : t = some j
        · subst t
          rw [Finsupp.single_eq_same]
          omega
        · simp [Finsupp.single_eq_of_ne ht]
      let e := d - Finsupp.single (some j) 1
      have he : e + Finsupp.single (some j) 1 = d := tsub_add_cancel_of_le le
      have hn : e.degree + 1 = n := by
        rw [← hd, ← he, map_add, Finsupp.degree_single]
      have hz : coeff e (pderiv (some j) (g i)) = 0 := by
        rw [flow, map_sum]
        apply Finset.sum_eq_zero
        intro k _
        rw [coeff_mul]
        apply Finset.sum_eq_zero
        intro p hp
        have eq : p.1 + p.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hlt : p.2.degree < n := by
          rw [← eq, map_add] at hn
          omega
        rw [ih _ hlt p.2 rfl k, mul_zero]
      rw [coeff_pderiv, he, ← Nat.cast_succ] at hz
      exact (mul_eq_zero.mp hz).resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  intro i
  ext d
  rw [vanish _ d rfl i, map_zero]

end Q484.CrystalFull
