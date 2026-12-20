import Q484.SignedFull.UniformRealized

namespace Q484.Signed
theorem tail_node_prices (P ρ E coefficient lift : ℝ) (D dim scale L : ℕ)
    (hr : 4 ≤ ρ) (hp : 1 ≤ P*ρ^(E-1))
    (hc : coefficient ≤ (2:ℝ)^(P*ρ^(E-1)))
    (hl : lift ≤ (2:ℝ)^(P*ρ^(E-1)))
    (hd : ((D:ℝ)+1)^dim ≤ (2:ℝ)^(P*ρ^(E-1)))
    (hs : (((1 + scale*(L+L*L+L*L) : ℕ):ℝ)^D)^dim ≤ (2:ℝ)^(P*ρ^(E-1))) :
    ((D:ℝ)+1)^dim * ((coefficient+lift) *
      (((1 + scale*(L+L*L+L*L) : ℕ):ℝ)^D)^dim) ≤ (2:ℝ)^(P*ρ^E) := by
  let b := P*ρ^(E-1)
  have hb : 2 ≤ (2:ℝ)^b := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp
  have hsum : coefficient + lift ≤ (2:ℝ)^(b+b) := by
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact (add_le_add hc hl).trans (by nlinarith)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hsum hs (by positivity) (by positivity))
    (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_
  change (2:ℝ)^b * ((2:ℝ)^(b+b) * (2:ℝ)^b) ≤ _
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2), ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have heq : P*ρ^E = b*ρ := by
    unfold b
    rw [mul_assoc, ← Real.rpow_add_one (by linarith : ρ ≠ 0), sub_add_cancel]
  rw [heq]
  change 1 ≤ b at hp
  nlinarith
end Q484.Signed
