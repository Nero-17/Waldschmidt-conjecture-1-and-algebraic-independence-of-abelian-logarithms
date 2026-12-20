import Q484.Quant.Support
import Q484.Smooth.SimplexMass
import Q484.Scales.LogScale

namespace Q484.Signed.Direct
open Q484.Scales Q484.Smooth Filter MvPolynomial

theorem chosenPsiDyadicMass (V : Type) [Fintype V] (b : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {F : Type} [Field F] (p : MvPolynomial V F)
      {D bits : ℕ} {G : ℝ}, p.totalDegree ≤ D →
      (∀ (ψ : F →+* ℂ) j, ‖ψ (p.coeff j)‖ ≤ Real.exp G) →
      (D:ℝ) ≤ (m:ℝ)*smoothR m^(b+7) →
      G + bits*Real.log 2 ≤ (m:ℝ)*smoothR m^(b+7) →
      ∀ ψ : F →+* ℂ, simplexMass (MvPolynomial.map ψ p) ≤ Real.exp ((m:ℝ)*smoothR m^(b+10)) := by
  classical
  filter_upwards [smooth_top.eventually (eventually_ge_atTop ((Fintype.card V:ℝ)+1))] with m hm
  intro F _ p D bits G hp hcoeff hD hG ψ
  have hR : 1 ≤ smoothR m := le_trans (by simp) hm
  have hcard : (p.support.card:ℝ) ≤ ((D:ℝ)+1)^Fintype.card V := by
    exact_mod_cast Q484.Quant.supportCardBound p hp
  have hg : G ≤ (m:ℝ)*smoothR m^(b+7) :=
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg bits)
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))).trans hG
  unfold simplexMass
  rw [support_map_of_injective _ ψ.injective]
  simp only [coeff_map]
  refine (Finset.sum_le_sum (fun j _ => hcoeff ψ j)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (hcard.trans (pow_le_pow_left₀ (by positivity)
    (Real.add_one_le_exp (D:ℝ)) _)) (Real.exp_pos G).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have hr : (Fintype.card V:ℝ)+1 ≤ smoothR m^3 :=
    hm.trans (le_self_pow₀ hR (by decide))
  calc
    _ ≤ (Fintype.card V:ℝ)*((m:ℝ)*smoothR m^(b+7)) + (m:ℝ)*smoothR m^(b+7) :=
      add_le_add (mul_le_mul_of_nonneg_left hD (by positivity)) hg
    _ = ((m:ℝ)*smoothR m^(b+7))*((Fintype.card V:ℝ)+1) := by ring
    _ ≤ ((m:ℝ)*smoothR m^(b+7))*smoothR m^3 :=
      mul_le_mul_of_nonneg_left hr (le_trans (by positivity) hD)
    _ = _ := by rw [mul_assoc, ← pow_add]

#print axioms chosenPsiDyadicMass
end Q484.Signed.Direct
