import Q484.Perimeter.DetRank

namespace Q484.Unnumbered

/-- Appendix B. Retain the finite strict bound before passing to logarithmic costs. -/
theorem modular_plane_rank {E B d : ℕ} (hd : d = 2^E) (he : 0 < E)
    (C G L : Matrix (Fin d) (Fin d) ℝ) (decomp : 1 = C + G + L)
    (hC : ∀ i j, ∃ a : ℤ, (2:ℝ)^B * C i j = a)
    (hG : ∀ i j, ∃ a : ℤ, G i j = (2:ℝ)^(4*E) * a)
    (hL : ∀ i j, |L i j| ≤ 1/(2:ℝ)^(4*E)) :
    (4*E-1)*d < (4*E+B)*C.rank := by
  obtain ⟨_,lo,hi,_⟩ := Perimeter.determinant_rank hd he C G L decomp hC hG hL
  have ht : 1 + 1/(2:ℝ)^(3*E) < 2 := by
    have h : 1 < (2:ℝ)^(3*E) := one_lt_pow₀ (by norm_num) (by omega)
    linarith [(div_lt_one (show (0:ℝ) < 2^(3*E) by positivity)).mpr h]
  have hp : (2:ℝ)^(4*E*(d-C.rank)) < 2^(d+B*C.rank) := by
    rw [pow_add]
    exact lt_of_le_of_lt ((div_le_iff₀ (by positivity)).mp (lo.trans hi))
      (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ ht (by positivity)
        (show d ≠ 0 by rw [hd]; positivity)) (by positivity))
  have hx := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hp
  rw [Nat.mul_sub] at hx
  rw [Nat.sub_mul, one_mul, Nat.add_mul]
  have hr : 0 < C.rank := (Perimeter.determinant_rank hd he C G L decomp hC hG hL).2.2.2.1
  have : 0 < 4*E*C.rank := by positivity
  omega

end Q484.Unnumbered

#print axioms Q484.Unnumbered.modular_plane_rank
