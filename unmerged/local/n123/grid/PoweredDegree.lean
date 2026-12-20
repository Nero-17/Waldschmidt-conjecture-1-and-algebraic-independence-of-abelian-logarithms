import Q484.Moving25.ActualGrid

namespace Q484.OnePlaceFull
open MvPolynomial

variable {σ R : Type} [CommSemiring R]

theorem n3_degree_sum (xs : List (MvPolynomial σ R)) (d : ℕ)
    (h : ∀ x ∈ xs, x.totalDegree ≤ d) : xs.sum.totalDegree ≤ d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons]
    exact (totalDegree_add _ _).trans (max_le (h x (by simp))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem n3_degree_prod (xs : List (MvPolynomial σ R)) (d : ℕ)
    (h : ∀ x ∈ xs, x.totalDegree ≤ d) :
    xs.prod.totalDegree ≤ xs.length * d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (xs.length * d)]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (h x (by simp))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- Each contraction is a sum of monomials in entries of the fixed tensor.
The paths already include all copies of the tensor power. -/
theorem n3_powered_degree (H : MvPolynomial σ R) (T shiftDegree pathLength : ℕ)
    (paths : List (List (MvPolynomial σ R)))
    (hlen : ∀ p ∈ paths, p.length ≤ pathLength)
    (hf : ∀ p ∈ paths, ∀ f ∈ p, f.totalDegree ≤ shiftDegree ∨
      ∃ terms : List (List (MvPolynomial σ R)), f = (terms.map List.prod).sum ∧
        ∀ t ∈ terms, t.length ≤ T ∧ ∀ x ∈ t, x.totalDegree ≤ H.totalDegree) :
    (paths.map List.prod).sum.totalDegree ≤
      pathLength * max shiftDegree (T * H.totalDegree) := by
  apply n3_degree_sum
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  refine (n3_degree_prod p (max shiftDegree (T * H.totalDegree)) ?_).trans
    (Nat.mul_le_mul_right _ (hlen p hp))
  intro f h
  rcases hf p hp f h with hs | ⟨terms, rfl, ht⟩
  · exact hs.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    apply n3_degree_sum
    intro y hy
    obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp hy
    exact (n3_degree_prod t _ (ht t hmem).2).trans
      (Nat.mul_le_mul_right _ (ht t hmem).1)

/-- The grid threshold is b+2, with b = a + max q (u+1).
Here a bounds powered path length, q the shift exponent and u the
truncation exponent. The fixed degree is absorbed by one radius factor. -/
theorem n3_grid_exponent (H : MvPolynomial σ R) (T shiftDegree pathLength : ℕ)
    (scale radius a q u : ℝ) (hs : 0 ≤ scale) (hr : 0 < radius)
    (hH : (H.totalDegree : ℝ) ≤ radius)
    (hlen : (pathLength : ℝ) ≤ radius ^ a)
    (hshift : (shiftDegree : ℝ) ≤ scale * radius ^ q)
    (hT : (T : ℝ) ≤ scale * radius ^ u) (hr1 : 1 ≤ radius) :
    ((pathLength * max shiftDegree (T * H.totalDegree) : ℕ) : ℝ) ≤
      scale * radius ^ (a + max q (u+1)) := by
  rw [Nat.cast_mul, Nat.cast_max, Nat.cast_mul, Real.rpow_add hr]
  rw [← mul_assoc, mul_comm scale (radius ^ a), mul_assoc]
  refine mul_le_mul hlen (max_le ?_ ?_) (by positivity) (by positivity)
  · exact hshift.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr1 (le_max_left _ _)) hs)
  · refine (mul_le_mul hT hH (by positivity) (by positivity)).trans ?_
    rw [mul_assoc]

    have he : radius ^ u * radius = radius ^ (u+1) := by rw [Real.rpow_add hr, Real.rpow_one]
    rw [he]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr1 (le_max_right _ _)) hs

#print axioms n3_powered_degree
#print axioms n3_grid_exponent
end Q484.OnePlaceFull

