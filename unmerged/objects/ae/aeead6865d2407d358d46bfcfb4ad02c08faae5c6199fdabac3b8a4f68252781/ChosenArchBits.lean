import Q484.HeightGrid.ArchEstimates

namespace Q484.HeightGrid

theorem receive_arch_bits {E X Y : Type} [Fintype E] [Fintype X] [Fintype Y]
    (good : E → Prop) [DecidablePred good] (t : ℕ)
    {A H e x y u η loss bad paid : ℝ}
    (hA : 0 ≤ A) (ha : A ≤ (2:ℝ)^H) (hH : 0 ≤ H)
    (he : (Fintype.card E : ℝ) ≤ (2:ℝ)^e)
    (hx : (Fintype.card X : ℝ) ≤ (2:ℝ)^x)
    (hy : (Fintype.card Y : ℝ) ≤ (2:ℝ)^y)
    (ht : (t : ℝ) ≤ (2:ℝ)^u) (hη : 0 ≤ η) (hη' : η ≤ (2:ℝ)^(-loss))
    (hb : e + ((x+y)*t/2 + H*t) ≤ bad)
    (hp : e + ((x+y)*t/2 + (u-loss + (H+1)*t)) ≤ paid) :
    ((Finset.univ.filter (fun σ => ¬ good σ)).card : ℝ) *
      (Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) * A ^ t) ≤ (2:ℝ)^bad ∧
    ((Finset.univ.filter good).card : ℝ) *
      (Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
        (t * η * (A + 1) ^ t)) ≤ (2:ℝ)^paid := by
  have hc : ∀ s : Finset E, (s.card:ℝ) ≤ (2:ℝ)^e := by
    intro s
    exact (Nat.cast_le.mpr (Finset.card_le_univ s)).trans he
  have hdim : Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) ≤
      (2:ℝ)^((x+y)*t/2) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
    convert mul_le_mul (pow_le_pow_left₀ (by positivity) hx t)
      (pow_le_pow_left₀ (by positivity) hy t) (by positivity) (by positivity) using 1
    rw [← mul_pow,← Real.rpow_add (by norm_num : (0:ℝ) < 2),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  have hplus : A+1 ≤ (2:ℝ)^(H+1) := by
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_one]
    linarith [Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hH]
  constructor
  · refine (mul_le_mul (hc _) (mul_le_mul hdim (pow_le_pow_left₀ hA ha t)
      (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2),← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hb
  · have hinner := mul_le_mul (mul_le_mul ht hη' hη (by positivity))
      (pow_le_pow_left₀ (by positivity) hplus t) (by positivity) (by positivity)
    refine (mul_le_mul (hc _) (mul_le_mul hdim hinner (by positivity) (by positivity))
      (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2),← Real.rpow_add (by norm_num : (0:ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2),← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

#print axioms receive_arch_bits
end Q484.HeightGrid
