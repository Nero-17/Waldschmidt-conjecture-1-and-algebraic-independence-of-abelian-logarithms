import Q484.Mixed.ExpRadius

namespace Q484.CrystalFull

variable (K : Type*) [NormedField K] [CharZero K] [IsUltrametricDist K]

theorem jetFactorial_prime {p : ℕ} (hp : p.Prime) (hs : ‖(p : K)‖ < 1) :
    1 ≤ ‖(p : K)‖⁻¹ ∧ ∀ n : ℕ, ‖(n.factorial : K)⁻¹‖ ≤ ‖(p : K)‖⁻¹ ^ n := by
  have hpos : 0 < ‖(p : K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hlarge : 1 < ‖(p : K)⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ hpos).mpr hs
  let _ : NontriviallyNormedField K :=
    { ‹NormedField K› with non_trivial := ⟨_, hlarge⟩ }
  refine ⟨by rw [norm_inv] at hlarge; exact hlarge.le, ?_⟩
  intro n
  have he : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have h : ‖(p : K)‖ ^ (p-1) ≤ ‖(p : K)‖ := by
    simpa only [pow_one] using pow_le_pow_of_le_one hpos.le hs.le he
  rw [norm_inv,inv_pow]
  exact inv_anti₀ (pow_pos hpos n) (Q484.Mixed.factorial_norm_ge_pow hp hs hpos.le hs.le h n)

/-- Includes trivially valued rational subfields. -/
theorem jetFactorial :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ‖(n.factorial : K)⁻¹‖ ≤ C ^ n := by
  by_cases h : ∃ p : ℕ, p.Prime ∧ ‖(p : K)‖ < 1
  · obtain ⟨p,hp,hs⟩ := h
    exact ⟨_,jetFactorial_prime K hp hs⟩
  have units (n : ℕ) (hn : 0 < n) : ‖(n : K)‖ = 1 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases he : n = 1
      · simp [he]
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
      have hu : ‖(p : K)‖ = 1 := le_antisymm (IsUltrametricDist.norm_natCast_le_one K p)
        (le_of_not_gt (fun hs => h ⟨p,hp,hs⟩))
      have hq := ih (n/p) (Nat.div_lt_self hn hp.one_lt)
        (Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos)
      calc
        ‖(n : K)‖ = ‖((p * (n / p) : ℕ) : K)‖ := by rw [Nat.mul_div_cancel' hd]
        _ = 1 := by rw [Nat.cast_mul,norm_mul,hu,hq,mul_one]
  exact ⟨1,le_rfl,fun n => by rw [norm_inv,units _ (Nat.factorial_pos n),inv_one,one_pow]⟩

theorem jetFactorial_product {σ : Type*} {C : ℝ} (hc : 1 ≤ C)
    (hf : ∀ n : ℕ, ‖(n.factorial : K)⁻¹‖ ≤ C ^ n)
    (d : σ →₀ ℕ) {J : ℕ} (hj : d.degree ≤ J) :
    ‖∏ i ∈ d.support, ((d i).factorial : K)⁻¹‖ ≤ C ^ J := by
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (s := d.support) (fun i _ => norm_nonneg (((d i).factorial : K)⁻¹)) (fun i _ => hf (d i))).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ hc hj

end Q484.CrystalFull



