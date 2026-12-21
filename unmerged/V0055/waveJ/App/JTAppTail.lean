import JSAppEnergy

namespace Q484.JAppHetero

/-- Lines 5182–5187. The cut is strict even when l*n is integral. -/
theorem strict_binomial_tail25 (n : ℕ) (l ε : ℝ) (he : 0 ≤ ε) :
    (∑ j ∈ (Finset.range (n+1)).filter (fun j : ℕ => l * n < (j : ℝ)),
      ε ^ j * (1 + ε) ^ (n-j) * (n.choose j : ℝ)) ≤
      ((2 : ℝ) ^ (-l) * (1 + 3 * ε)) ^ n := by
  classical
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    show 1 + 3 * ε = 2 * ε + (1 + ε) by ring, add_pow, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (by intros; positivity))
  intro j hj
  have cut := (Finset.mem_filter.mp hj).2
  have h : 1 ≤ (2 : ℝ) ^ (-l * n) * 2 ^ j := by
    rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.one_le_rpow (by norm_num) (by linarith)
  rw [mul_pow]
  calc
    _ ≤ ((2 : ℝ) ^ (-l * n) * 2 ^ j) *
        (ε ^ j * (1 + ε) ^ (n-j) * (n.choose j : ℝ)) :=
      le_mul_of_one_le_left (by positivity) h
    _ = _ := by ring

theorem strict_joint_tail25 {J P S : Type} [Fintype P] [Fintype S]
    [Nonempty P] [Nonempty S] [Fintype J] (n : ℕ) (l ε K : ℝ)
    (he : 0 < ε) (hk : 0 < K) (x : ℕ → P × S × J → ℝ)
    (hx : ∀ j ∈ (Finset.range (n+1)).filter (fun j : ℕ => l * n < (j : ℝ)),
      ∑ z, x j z ^ 2 ≤
        (K * (ε ^ j * (1 + ε) ^ (n-j) * (n.choose j : ℝ))) ^ 2) :
    ∃ p : P, ∃ u : S, (∑ z : J, (∑ j ∈ (Finset.range (n+1)).filter
      (fun j : ℕ => l * n < (j : ℝ)), x j (p,u,z)) ^ 2) ≤
      (K * ((2 : ℝ) ^ (-l) * (1 + 3 * ε)) ^ n) ^ 2 /
        ((Fintype.card P : ℝ) * Fintype.card S) := by
  classical
  obtain ⟨p,u,h⟩ := joint_tail_sample25
    ((Finset.range (n+1)).filter (fun j : ℕ => l * n < (j : ℝ))) x
    (fun j => K * (ε ^ j * (1 + ε) ^ (n-j) * (n.choose j : ℝ))) (by
      intro j hj
      have hjn := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hc : 0 < n.choose j := Nat.choose_pos (by omega)
      positivity) hx
  refine ⟨p,u,h.trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
  rw [← Finset.mul_sum]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (strict_binomial_tail25 n l ε he.le) hk.le) 2

end Q484.JAppHetero

