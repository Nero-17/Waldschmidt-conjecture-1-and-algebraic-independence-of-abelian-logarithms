import Q484.SingleCrystal.StreamPrincipalBudget
import Q484.Scales.CoordinateSize
namespace Q484.SingleCrystal
open Q484.Scales Filter
set_option maxHeartbeats 2000000

theorem streamPrincipalX {U M T bits₀ waves rank dim t bits : ℕ} {opBound : ℝ}
    (ht : 3 ≤ t) (hn : bits+1 ≤ U) (hexp : 2*U+2*M+T+1 ≤ t)
    (hw : (waves:ℝ) ≤ 2^t) (hr : (rank:ℝ) ≤ 2^t)
    (hd : (dim:ℝ) ≤ 2^t) (hop : 0 ≤ opBound) (ho : opBound ≤ 2^t) :
    (dim:ℝ)^(bits+1) * (2^M + 2 / (2:ℝ)^bits₀)^2 *
      ((waves:ℝ) * ((1 + 2 / (2:ℝ)^bits₀) * opBound) +
       (rank:ℝ) * (1 + 2 / (2:ℝ)^bits₀) * (2^(2*U+2*M+T+1) + 2 / (2:ℝ)^bits₀))^bits + 1 ≤
      (2:ℝ)^((t*(16*U):ℕ):ℝ) := by
  let B := (2:ℝ)^t
  have h8 : 8 ≤ B := le_trans (by norm_num : (8:ℝ) ≤ 2^3)
    (pow_le_pow_right₀ (by norm_num) ht)
  have h1 : 1 ≤ B := by linarith
  have h0 := zero_le_one.trans h1
  have hf : 2/(2:ℝ)^bits₀ ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hs : 1+2/(2:ℝ)^bits₀ ≤ B := by linarith
  have he : (2:ℝ)^(2*U+2*M+T+1)+2/(2:ℝ)^bits₀ ≤ 2*B := by
    have hx : (2:ℝ)^(2*U+2*M+T+1) ≤ B := pow_le_pow_right₀ (by norm_num) hexp
    linarith
  have hm : (2:ℝ)^M+2/(2:ℝ)^bits₀ ≤ B^2 := by
    have hx : (2:ℝ)^M ≤ B := pow_le_pow_right₀ (by norm_num) (by omega : M ≤ t)
    linarith [mul_le_mul_of_nonneg_right h8 h0]
  have ha : (waves:ℝ)*((1+2/(2:ℝ)^bits₀)*opBound) +
      (rank:ℝ)*(1+2/(2:ℝ)^bits₀)*(2^(2*U+2*M+T+1)+2/(2:ℝ)^bits₀) ≤ B^4 := by
    calc
      _ ≤ B*(B*B)+B*B*(2*B) := by gcongr
      _ ≤ B^4 := by linarith only [mul_le_mul_of_nonneg_right h8 (pow_nonneg h0 3),pow_nonneg h0 3]
  rw [Real.rpow_natCast,pow_mul (2:ℝ) t]
  calc
    _ ≤ B^(bits+1)*(B^2)^2*(B^4)^bits + 1 := by gcongr
    _ = B^(bits+1+2*2+4*bits) + 1 := by rw [pow_add B (bits+1+2*2),pow_add B (bits+1),pow_mul,pow_mul]
    _ ≤ B^(bits+1+2*2+4*bits+1) := by
      rw [pow_succ]
      have hx : 1 ≤ B^(bits+1+2*2+4*bits) := one_le_pow₀ h1
      linarith only [hx,mul_le_mul_of_nonneg_left h8 (zero_le_one.trans hx)]
    _ ≤ _ := pow_le_pow_right₀ h1 (by omega)

theorem streamPrincipalSize {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ}
    (hk : 0 < k) (e : ℕ) {a : ℝ} (ha : 0 < a) (β r : ℝ) :
    ∀ᶠ i in atTop,
    let U := auxU k (m i)
    ∀ {t bits degree : ℕ}, 3 ≤ t → (t:ℝ) ≤ (m i:ℝ)*smoothR (m i)^r →
      bits+1 ≤ U → degree ≤ (m i)^e →
    let sz := ((t*(16*U):ℕ):ℝ)
    1 ≤ sz ∧ (degree:ℝ) ≤ 2^sz ∧ 3*(bits:ℝ)+2*U ≤ sz ∧
      sz + 3*((U^100:ℕ):ℝ)*sz ≤ precision a (m i) (D i)/2 * smoothR (m i)^(β-1) := by
  filter_upwards [h.absorb k 128 101 (r-(β-1)) (show 0 < 2*a by positivity),
    h.m_top.eventually (coordinate_half hk e)] with i hab hf
  intro U t bits degree ht htop hn hd sz
  have hU : 1 ≤ U := by omega
  have hu : (1:ℝ) ≤ U := by exact_mod_cast hU
  have hsz : 16*U ≤ t*(16*U) := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨by unfold sz; exact_mod_cast (by omega : 1 ≤ t*(16*U)),?_,?_,?_⟩
  · unfold sz
    rw [Real.rpow_natCast]
    exact_mod_cast hd.trans (hf.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show auxU k (m i)/2 ≤ t*(16*U) by change U/2 ≤ _; omega)))
  · unfold sz
    exact_mod_cast (by omega : 3*bits+2*U ≤ t*(16*U))
  · have h100 : 1 ≤ (U:ℝ)^100 := one_le_pow₀ hu
    have hR := smoothR_pos (m i)
    rw [Real.rpow_sub hR,← mul_div_assoc] at hab
    have hpow : 128*(U:ℝ)^101*smoothR (m i)^r ≤ (D i:ℝ)^(2*a)*smoothR (m i)^(β-1) := by
      simpa only [← Real.rpow_natCast,Nat.cast_ofNat] using
        (div_le_iff₀ (Real.rpow_pos_of_pos hR (β-1))).mp hab
    have hsz' : sz = (t:ℝ)*(16*U) := by simp only [sz,Nat.cast_mul,Nat.cast_ofNat]
    rw [hsz',Nat.cast_pow]
    calc
      _ ≤ 64*(U:ℝ)^101*t := by
        linarith only [mul_le_mul_of_nonneg_right h100 (show 0 ≤ (t:ℝ)*U by positivity)]
      _ ≤ 64*(U:ℝ)^101*((m i:ℝ)*smoothR (m i)^r) :=
        mul_le_mul_of_nonneg_left htop (by positivity)
      _ ≤ _ := by
        unfold precision
        linarith only [mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α:=ℝ) (m i))]
#print axioms streamPrincipalX
#print axioms streamPrincipalSize
end Q484.SingleCrystal
