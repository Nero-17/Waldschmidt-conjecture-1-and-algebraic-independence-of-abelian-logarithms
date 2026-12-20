import Q484.Scales.Absorption
namespace Q484.SingleCrystal
set_option maxHeartbeats 1600000

theorem streamPrincipalBudget {U M T bits waves rank dim j p t limit : ℕ}
    {opBound loss bound₀ B₁ : ℝ}
    (ht : 3 ≤ t)
    (hlimit : t*(2*p+15)+1 ≤ limit) (hu : t*(2*p+15) ≤ 2^U)
    (hexp : 2*U+2*M+T+1 ≤ t)
    (hw : (waves:ℝ) ≤ 2^t) (hr : (rank:ℝ) ≤ 2^t)
    (hd : (dim:ℝ) ≤ 2^t) (hj : (j:ℝ) ≤ 2^t)
    (hop : 0 ≤ opBound) (ho : opBound ≤ 2^t)
    (hl : loss ≤ 2^t) (hb : 0 ≤ bound₀) (hb' : bound₀ ≤ 2^t)
    (hc : 0 ≤ B₁) (hc' : B₁ ≤ 2^t) :
    let R := ((waves:ℝ)*((1+2/(2:ℝ)^bits)*opBound) +
      (rank:ℝ)*(1+2/(2:ℝ)^bits)*(2^(2*U+2*M+T+1)+2/(2:ℝ)^bits)+loss) +
      (2^M+2/(2:ℝ)^bits)+(2^M+2/(2:ℝ)^bits)
    let coreBound := (waves:ℝ)*((1+2/(2:ℝ)^bits)*((j:ℝ)*B₁)^p)
    let budget := (2:ℝ)^(t*(2*p+15))
    R ≤ ((2:ℝ)^t)^4 ∧ coreBound ≤ ((2:ℝ)^t)^(2*p+2) ∧
    ((dim:ℝ)*bound₀+1)^2*R+coreBound ≤ budget ∧
    1 ≤ budget ∧ budget+2/(2:ℝ)^(2^U:ℕ) ≤ 2^limit ∧ budget ≤ 2^(2^U:ℕ) := by
  intro R coreBound budget
  let B := (2:ℝ)^t
  have h8 : 8 ≤ B := by
    exact le_trans (by norm_num : (8:ℝ) ≤ 2^3) (pow_le_pow_right₀ (by norm_num) ht)
  have h1 : 1 ≤ B := by linarith
  have h0 : 0 ≤ B := zero_le_one.trans h1
  have hfrac (n : ℕ) : 2/(2:ℝ)^n ≤ 2 :=
    div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hsum : 1+2/(2:ℝ)^bits ≤ B := by linarith [hfrac bits]
  have h2 : (2:ℝ)^(2*U+2*M+T+1)+2/(2:ℝ)^bits ≤ 2*B := by
    have he : (2:ℝ)^(2*U+2*M+T+1) ≤ B := pow_le_pow_right₀ (by norm_num) hexp
    linarith [hfrac bits]
  have h3 : (2:ℝ)^M+2/(2:ℝ)^bits ≤ 2*B := by
    have he : (2:ℝ)^M ≤ B := pow_le_pow_right₀ (by norm_num) (by omega : M ≤ t)
    linarith [hfrac bits]
  have hR : R ≤ B^4 := by
    calc
      R ≤ B*(B*B)+B*B*(2*B)+B+(2*B)+(2*B) := by
        unfold R
        gcongr
      _ ≤ B^4 := by
        have hB : B ≤ B^3 := by simpa using (pow_le_pow_right₀ h1 (by decide : 1 ≤ 3))
        linarith only [hB,mul_le_mul_of_nonneg_right h8 (pow_nonneg h0 3)]
  have hcore : coreBound ≤ B^(2*p+2) := by
    calc
      coreBound ≤ B*(B*(B*B)^p) := by unfold coreBound; gcongr
      _ = B^(2*p+2) := by rw [pow_add,pow_mul,sq B]; ring
  refine ⟨hR,hcore,?_,one_le_pow₀ (by norm_num),?_,pow_le_pow_right₀ (by norm_num) hu⟩
  · have hdim : (dim:ℝ)*bound₀+1 ≤ B^3 := by
      have he : (dim:ℝ)*bound₀ ≤ B*B := by gcongr
      linarith only [he,(show 1 ≤ B^2 from one_le_pow₀ h1),mul_le_mul_of_nonneg_right h8 (pow_nonneg h0 2)]
    have hp : ((dim:ℝ)*bound₀+1)^2*R ≤ (B^3)^2*B^4 :=
      (mul_le_mul_of_nonneg_left hR (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdim 2) (by positivity))
    have hi : (B^3)^2*B^4 ≤ B^(2*p+14) := by
      rw [← pow_mul,← pow_add]
      exact pow_le_pow_right₀ h1 (by omega)
    have hj' := hcore.trans (pow_le_pow_right₀ h1 (by omega : 2*p+2 ≤ 2*p+14))
    unfold budget
    rw [pow_mul,show 2*p+15 = 2*p+14+1 by omega,pow_succ]
    change _ ≤ B^(2*p+14)*B
    linarith only [hp.trans hi,hj',mul_le_mul_of_nonneg_left (show 2 ≤ B by linarith) (pow_nonneg h0 (2*p+14))]
  · have hge : 2 ≤ budget := by
      simpa [budget] using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show 1 ≤ t*(2*p+15) from Nat.mul_pos (by omega) (by omega)))
    have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hlimit
    rw [pow_succ] at he
    unfold budget at hge ⊢
    linarith only [he,hge,hfrac (2^U)]
#print axioms streamPrincipalBudget
end Q484.SingleCrystal

