import Q484.Unnumbered.AppBPriceTailN6

namespace Q484.Unnumbered
open scoped Classical

/-- Paths carry their own labels, so equal pin settings are counted with multiplicity.
The modular error is charged to the individual compression blocks. -/
theorem appBPathWindowN7 {E n : ℕ} {X err : ℝ} {P : Type*}
    (j : Fin n → ℤ) (paths : Fin n → Finset P) (sign : Fin n → P → ℤ)
    (unit : ∀ i, ∀ p ∈ paths i, |sign i p| ≤ 1)
    (count : ((∑ i, (paths i).card : ℕ) : ℝ) ≤ (2 : ℝ)^(X + err))
    (original : Fin n → ℝ) (loss : Fin n → ℝ)
    (localBound : ∀ i, ∃ a : ℤ,
      |(∑ p ∈ paths i, (2 : ℝ)^(j i) * sign i p) - original i -
        (2 : ℝ)^(20*E) * a| ≤ loss i)
    (budget : (∑ i, loss i) ≤ (2 : ℝ)^(-(20*(E : ℤ)))) :
    CompressedPathsN6 E X err
      (∑ i ∈ Finset.univ.filter (fun i => -(30*(E : ℤ)) ≤ j i ∧ j i < 20*(E : ℤ)),
        ∑ p ∈ paths i, (2 : ℝ)^(j i) * sign i p)
      (∑ i, original i) := by
  classical
  let c (i : Fin n) : ℤ := ∑ p ∈ paths i, sign i p
  have group (i : Fin n) :
      (∑ p ∈ paths i, (2 : ℝ)^(j i) * sign i p) = (2 : ℝ)^(j i) * c i := by
    rw [← Finset.mul_sum, show c i = ∑ p ∈ paths i, sign i p from rfl, Int.cast_sum]
  refine ⟨n, j, c, fun i => (paths i).card, ?_, count, ?_, ?_⟩
  · intro i
    have h : |c i| ≤ ((paths i).card : ℤ) := by
      calc
        _ ≤ ∑ p ∈ paths i, |sign i p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ paths i, (1 : ℤ) := Finset.sum_le_sum (unit i)
        _ = _ := by simp
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  · simp_rw [group]
    rw [Finset.sum_filter]
  · choose a ha using localBound
    refine ⟨∑ i, a i, ?_⟩
    simp_rw [group] at ha
    rw [Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine (Finset.sum_le_sum (fun i _ => ha i)).trans (budget.trans ?_)
    rw [show 20*(E : ℤ) = ((20*E : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]

#print axioms appBPathWindowN7
end Q484.Unnumbered
