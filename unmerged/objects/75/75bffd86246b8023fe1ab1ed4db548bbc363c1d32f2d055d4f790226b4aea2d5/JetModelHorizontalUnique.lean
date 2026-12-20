import Mathlib
namespace Q484.CrystalFull
open MvPowerSeries Matrix

theorem jetModelHorizontalUnique {σ K I : Type*} [Field K] [CharZero K] [Fintype I]
    (M : σ → Matrix I I (MvPowerSeries σ K))
    (P Q : Matrix I I (MvPowerSeries σ K))
    (init : P.map constantCoeff = Q.map constantCoeff)
    (hp : ∀ i, P.map (pderiv i) = M i * P)
    (hq : ∀ i, Q.map (pderiv i) = M i * Q) : P = Q := by
  classical
  let G := P-Q
  have flow (t : σ) (i j : I) : pderiv t (G i j) = ∑ k, M t i k * G k j := by
    change pderiv t (P i j-Q i j) = (M t * (P-Q)) i j
    rw [map_sub,mul_sub,← hp,← hq]
    rfl
  have vanish (n : ℕ) (d : σ →₀ ℕ) (hd : d.degree = n) (i j : I) :
      coeff d (G i j) = 0 := by
    induction n using Nat.strong_induction_on generalizing d i with
    | ind n ih =>
      by_cases z : ∀ t, d t = 0
      · have e : d = 0 := by ext t; exact z t
        rw [e,coeff_zero_eq_constantCoeff]
        change constantCoeff (P i j-Q i j) = 0
        rw [map_sub,sub_eq_zero]
        exact congrArg (fun A => A i j) init
      push Not at z
      obtain ⟨t,ht⟩ := z
      have le : Finsupp.single t 1 ≤ d := by
        intro r
        by_cases hr : r = t
        · subst r; rw [Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hr]
      let e := d-Finsupp.single t 1
      have he : e+Finsupp.single t 1 = d := tsub_add_cancel_of_le le
      have hn : e.degree+1 = n := by rw [← hd,← he,map_add,Finsupp.degree_single]
      have hz : coeff e (pderiv t (G i j)) = 0 := by
        rw [flow,map_sum]
        apply Finset.sum_eq_zero
        intro k _
        rw [coeff_mul]
        apply Finset.sum_eq_zero
        intro p h
        have eq : p.1+p.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp h
        have hlt : p.2.degree < n := by rw [← eq,map_add] at hn; omega
        rw [ih _ hlt p.2 rfl k,mul_zero]
      rw [coeff_pderiv,he,← Nat.cast_succ] at hz
      exact (mul_eq_zero.mp hz).resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  apply sub_eq_zero.mp
  apply Matrix.ext
  intro i j
  change G i j = 0
  ext d
  rw [vanish _ d rfl,map_zero]
end Q484.CrystalFull
