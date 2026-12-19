import Q484.HeightFull.ChosenOrbitSigma

namespace Q484.HeightGrid.Direct

theorem directOrbitRows {F X Z : Type} [Field F] [NumberField F] [Fintype X]
    (w : Z → ℕ → F) (corr : Z → Matrix X X F) (T : Finset ℕ)
    {rank bits u M : ℕ} {W : ℝ}
    (hw : ∀ t k (τ : F →+* ℂ), ‖τ (w t k)‖ ≤ 1 + 2 / (2 : ℝ)^bits)
    (hc : ∀ t (τ : F →+* ℂ) i k, ‖τ (corr t i k)‖ ≤ (rank : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
        (2^(2*u+2*M+(⌈W⌉₊+u+1)+1) + 2 / (2 : ℝ)^bits))
    (hr : rank ≤ 2^u) (hx : Fintype.card X ≤ 2^u) (ht : T.card ≤ 2^u)
    (hu : (u:ℝ)+2 ≤ W) (hm : (M:ℝ) ≤ W) :
    ∀ (σ : F →ₐ[ℚ] ℂ) t x,
      (∑ k ∈ T, ‖σ (w t k)‖) + (∑ y, ‖σ (corr t x y)‖) ≤ (2:ℝ)^(20*W) := by
  let E := 2*u+2*M+(⌈W⌉₊+u+1)+1
  have h2 : (1:ℝ) ≤ 2 := by norm_num
  have he : 2 / (2:ℝ)^bits ≤ 2 :=
    div_le_self (by norm_num) (one_le_pow₀ h2)
  have hw' : 1 + 2 / (2:ℝ)^bits ≤ 2^(2:ℕ) := by linarith
  have he' : (2:ℝ)^E + 2 / (2:ℝ)^bits ≤ 2^(E+2) := by
    rw [pow_add (2:ℝ) E 2]
    refine (add_le_add le_rfl he).trans ?_
    calc
      _ ≤ (2:ℝ)^E + 2^E * 2 := add_le_add le_rfl
        (le_mul_of_one_le_left (by norm_num) (one_le_pow₀ h2))
      _ = (2:ℝ)^E * 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  have hr' : (rank:ℝ) ≤ 2^u := by exact_mod_cast hr
  have hx' : (Fintype.card X:ℝ) ≤ 2^u := by exact_mod_cast hx
  have ht' : (T.card:ℝ) ≤ 2^u := by exact_mod_cast ht
  intro σ t x
  have hw₁ : (∑ k ∈ T, ‖σ (w t k)‖) ≤ (2:ℝ)^(u+(u+2+(E+2))) := by
    refine (Finset.sum_le_sum (s := T) (fun k _ => (hw t k σ.toRingHom).trans hw')).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ (2:ℝ)^2)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ h2 (by omega)
  have hc₁ : (∑ y, ‖σ (corr t x y)‖) ≤ (2:ℝ)^(u+(u+2+(E+2))) := by
    have hentry (y : X) : ‖σ (corr t x y)‖ ≤ (2:ℝ)^(u+2+(E+2)) := by
      rw [pow_add _ (u+2),pow_add _ u]
      exact (hc t σ.toRingHom x y).trans (mul_le_mul
        (mul_le_mul hr' hw' (by positivity) (by positivity)) he' (by positivity) (by positivity))
    refine (Finset.sum_le_sum (s := Finset.univ) (fun y _ => hentry y)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_add _ u (u+2+(E+2))]
    exact mul_le_mul_of_nonneg_right hx' (by positivity)
  refine (add_le_add hw₁ hc₁).trans ?_
  rw [← mul_two,← pow_succ,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le h2
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ W by linarith)
  unfold E
  push_cast
  linarith

#print axioms directOrbitRows
end Q484.HeightGrid.Direct
