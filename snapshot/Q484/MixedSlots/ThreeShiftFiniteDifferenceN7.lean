import Q484.MixedSlots.ThreeShiftFiniteBallN7

namespace Q484.MixedSlots
open Filter

/-- The two indices are the total degree beyond the linear part and the
    exponent of the first variable. The finite inner sum includes both axes. -/
theorem threeShiftFiniteDifferenceN7 {K : Type} [NormedField K]
    (a : ℕ → ℕ → K) (x y z : K)
    (ultra : ∀ u v : K, ‖u - v‖ ≤ max ‖u‖ ‖v‖)
    (integral : ∀ n j : ℕ, j ≤ n + 2 → ‖a (n+2) j‖ ≤ 1)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (eval : HasSum (fun n : ℕ =>
      ∑ j ∈ Finset.range (n+3), a (n+2) j * x^j * y^(n+2-j)) (z - (x-y))) :
    ‖z - (x-y)‖ ≤ (max ‖x‖ ‖y‖)^2 := by
  let r := max ‖x‖ ‖y‖
  have hr : 0 ≤ r := le_max_of_le_left (norm_nonneg _)
  have hr1 : r ≤ 1 := (max_lt hx hy).le
  have sumBound : ∀ (s : Finset ℕ) (f : ℕ → K),
      (∀ j ∈ s, ‖f j‖ ≤ r^2) → ‖∑ j ∈ s, f j‖ ≤ r^2 := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.sum_empty, norm_zero]
      exact sq_nonneg _
    | @insert j s hj ih =>
      intro h
      rw [Finset.sum_insert hj]
      have h' := ultra (f j) (-(∑ i ∈ s, f i))
      rw [sub_neg_eq_add, norm_neg] at h'
      exact h'.trans (max_le (h _ (Finset.mem_insert_self _ _))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))
  apply le_of_tendsto (Filter.Tendsto.norm eval)
  refine Eventually.of_forall fun s => sumBound s _ ?_
  intro n _
  refine sumBound (Finset.range (n+3)) _ ?_
  intro j hj
  have hj' : j ≤ n+2 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  calc
    _ ≤ 1 * r^j * r^(n+2-j) := by
      have hx' : ‖x‖ ≤ r := le_max_left _ _
      have hy' : ‖y‖ ≤ r := le_max_right _ _
      have ha := integral n j hj'
      gcongr
    _ = r^(n+2) := by rw [one_mul, ← pow_add, Nat.add_sub_of_le hj']
    _ ≤ r^2 := by
      rw [pow_add]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hr hr1)

theorem threeShiftFiniteIntegralBallN7 {E K : Type} [AddCommGroup E] [NormedField K]
    (U : Set E) (T : E → K) (N : ℕ) (a : ℕ → ℕ → K)
    (zero : (0 : E) ∈ U) (origin : T 0 = 0)
    (hne : (N : K) ≠ 0) (hN : ‖(N : K)‖ ≤ 1)
    (ultra : ∀ x y : K, ‖x - y‖ ≤ max ‖x‖ ‖y‖)
    (integral : ∀ n j : ℕ, j ≤ n + 2 → ‖a (n+2) j‖ ≤ 1)
    (eval : ∀ x y, x ∈ U → y ∈ U → ‖T x‖ < 1 → ‖T y‖ < 1 →
      x - y ∈ U ∧ HasSum (fun n : ℕ =>
        ∑ j ∈ Finset.range (n+3), a (n+2) j * (T x)^j * (T y)^(n+2-j))
        (T (x-y) - (T x - T y))) :
    ∃ B : AddSubgroup E, ∀ x, x ∈ B ↔ x ∈ U ∧ ‖T x‖ < ‖(N : K)‖ := by
  apply threeShiftFiniteBallN7 U T N zero origin hne hN ultra
  intro x y hu hv hx hy
  obtain ⟨hmem, heval⟩ := eval x y hu hv hx hy
  exact ⟨hmem, threeShiftFiniteDifferenceN7 a _ _ _ ultra integral hx hy heval⟩

#print axioms threeShiftFiniteIntegralBallN7
end Q484.MixedSlots
