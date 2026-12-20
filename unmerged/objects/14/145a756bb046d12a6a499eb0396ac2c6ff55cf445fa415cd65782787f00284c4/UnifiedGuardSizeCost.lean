import Q484.SignedDirection.UnifiedGuardBudget
namespace Q484.SingleCrystal
open Q484.Scales Filter
set_option maxHeartbeats 2200000
theorem unifiedGuardSizeCost {m D : ℕ → ℕ} (paper : PaperScale m D) {k : ℕ}
    (hk : 0 < k) (e d : ℕ) (α r β : ℝ) (hβ : r+2 ≤ β) :
    ∀ᶠ i in atTop,
    let U := auxU k (m i)
    let R := smoothR (m i)
    let P := precision α (m i) (D i)
    ∀ (n t : ℕ), n+1 ≤ U → m i ≤ t → (t:ℝ) ≤ P*R^r →
    let sz := (11:ℝ)*U*t
    1 ≤ sz ∧ ((d*((m i)^k)^e:ℕ):ℝ) ≤ 2^sz ∧
    3*(n:ℝ)+2*U ≤ sz ∧
    sz + 3*((U^100:ℕ):ℝ)*sz ≤ P/2 * R^(β-1) := by
  filter_upwards [((U_top hk).comp paper.m_top).eventually (eventually_ge_atTop (d+k*e)),
    (paper.U_R k 101 (show (0:ℝ)<1 by norm_num)).def (show (0:ℝ)<1/88 by norm_num),
    paper.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop 1)] with i hu hU hm hR
  intro U R P n t hn ht htop sz
  change d+k*e ≤ U at hu
  change 1 ≤ R at hR
  have h1 : (1:ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
  have h2 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have h3 : (U:ℝ) ≤ U*t := le_mul_of_one_le_right (by positivity) h2
  have h4 : (n:ℝ) ≤ U := by exact_mod_cast (show n ≤ U by omega)
  refine ⟨by unfold sz; linarith,?_,by unfold sz; linarith,?_⟩
  · have hh : d*((m i)^k)^e ≤ 2^(11*U*t) := by
      have hd := (Nat.lt_two_pow_self (n:=d)).le
      have hm' := (Nat.lt_two_pow_self (n:=m i)).le
      calc
        _ ≤ 2^d*((2^(m i))^k)^e := by gcongr
        _ = 2^(d+m i*k*e) := by rw [pow_add,pow_mul,pow_mul]
        _ ≤ _ := by
          apply pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
          calc
            _ ≤ d*t+t*k*e := by gcongr; exact Nat.le_mul_of_pos_right _ (by omega)
            _ = (d+k*e)*t := by ring
            _ ≤ _ := Nat.mul_le_mul_right t (by omega)
    unfold sz
    have hh' : ((d*((m i)^k)^e:ℕ):ℝ) ≤ (2:ℝ)^(11*U*t:ℕ) := by exact_mod_cast hh
    rw [← Real.rpow_natCast] at hh'
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hh'
  · have hR' : 0 < R := by linarith
    have hp : 0 ≤ P := by unfold P precision; positivity
    have hU' : 88*(U:ℝ)^101 ≤ R := by
      change ‖(U:ℝ)^(101:ℝ)‖ ≤ 1/88 * ‖R^(1:ℝ)‖ at hU
      rw [Real.rpow_one,Real.norm_of_nonneg hR'.le,Real.norm_of_nonneg (by positivity),
        show (101:ℝ) = ((101:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hU
      linarith
    have hh : (1+3*(U:ℝ)^100)*22*U ≤ R := by
      have h := one_le_pow₀ h1 (n:=100)
      nlinarith only [hU',mul_le_mul_of_nonneg_right h (Nat.cast_nonneg U : (0:ℝ) ≤ U)]
    unfold sz
    rw [Nat.cast_pow]
    calc
      _ = ((1+3*(U:ℝ)^100)*22*U) * t / 2 := by ring
      _ ≤ R*(P*R^r)/2 := by gcongr
      _ = P/2 * R^(r+1) := by rw [Real.rpow_add hR',Real.rpow_one]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (by positivity)
#print axioms unifiedGuardSizeCost
end Q484.SingleCrystal
