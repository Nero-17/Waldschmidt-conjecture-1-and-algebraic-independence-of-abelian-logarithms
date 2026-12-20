import Q484.SingleCrystal.StreamWideGap
import Q484.SingleCrystal.StreamWideOp
import Q484.SingleCrystal.StreamWideLimit
namespace Q484.SingleCrystal
open Q484.Scales Filter
set_option maxHeartbeats 3000000

theorem streamWideBudget {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ}
    (hk : 0 < k) (L : ℕ) (a C r δ power : ℝ) (ha : 0 < a) (hc : 0 ≤ C)
    (hr : C+5 ≤ r) (hp : r+1 ≤ power) (hd : δ ≤ power) :
    ∀ᶠ i in atTop,
    let P := precision a (m i) (D i)
    let R := smoothR (m i)
    let B := P*R^C
    let U := auxU k (m i)
    let p := k*(3*2^k)
    let tol := (2:ℝ)^(-3*P*R^power)
    ∀ {dim size degree bits bits₀ : ℕ} {mass₀ bound₀ B₁ b₁ : ℝ},
      dim ≤ 2^(U/2) → size ≤ (m i)^L → bits ≤ U → (bits₀:ℝ) ≤ (m i:ℝ)*R^r →
      mass₀ ≤ (2:ℝ)^B → (degree:ℝ) ≤ B →
      bound₀ ≤ (2:ℝ)^B → B₁ ≤ (2:ℝ)^B → b₁ ≤ (2:ℝ)^B →
      ∃ t : ℕ, 3 ≤ t ∧ bits₀ ≤ t ∧ (t:ℝ) ≤ P*R^r ∧
        (1+(dim:ℝ)*(max 1 mass₀)^k)^p * (max 1 (size:ℝ))^(p*(k*degree)) ≤ 2^t ∧
        bound₀ ≤ 2^t ∧ B₁ ≤ 2^t ∧ b₁ + (tol+tol) ≤ 2^t ∧
        tol+tol ≤ (2:ℝ)^(-(P/2*R^δ) -
          (((t:ℝ)+((t*4:ℕ):ℝ))*((bits:ℝ)+1)+bits+t+2+(p:ℝ)+((t:ℝ)+t)*(p:ℝ))) := by
  filter_upwards [streamWideGap h k (k*(3*2^k)) a r δ power hp hd,
    h.m_top.eventually (grid_size hk L), h.m_top.eventually (eventually_ge_atTop 1),
    h.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop (4+(k:ℝ)+((k*(3*2^k):ℕ):ℝ))),
    (h.U_R k 1 zero_lt_one).def zero_lt_one] with i gap size₀ hm hd₀ hR hu
  intro P R B U p tol dim size degree bits bits₀ mass₀ bound₀ B₁ b₁ hdim hsize hbits hbits₀ hmass hdegree hbound hB₁ hb₁
  have hr₀ : 4+(k:ℝ)+(p:ℝ) ≤ R := hR
  have hr₁ : 4 ≤ R := by linarith [Nat.cast_nonneg (α:=ℝ) p]
  have hpos : 0 < R := by linarith
  have h1 : 1 ≤ R := by linarith
  have hU : (U:ℝ) ≤ R := by
    simpa only [Real.rpow_one,one_mul,Real.norm_eq_abs,Nat.abs_cast,abs_of_pos (smoothR_pos _)] using hu
  have hP : (m i:ℝ) ≤ P := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (by exact_mod_cast hd₀) (by positivity : 0 ≤ 2*a))
  have hP' : 1 ≤ P := (show (1:ℝ) ≤ m i by exact_mod_cast hm).trans hP
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hP' (Real.one_le_rpow h1 hc)
  have hB₀ : 0 ≤ B := by linarith
  have h4 : 4 ≤ R^4 := hr₁.trans (by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 4))
  let t := max bits₀ ⌈B*R^4⌉₊
  have ht : B*R^4 ≤ (t:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have ht' : B+1 ≤ (t:ℝ) := by nlinarith
  have ht₃ : 3 ≤ t := by exact_mod_cast (show (3:ℝ) ≤ t by nlinarith)
  have htop : (t:ℝ) ≤ P*R^r := by
    rw [show t = max bits₀ ⌈B*R^4⌉₊ from rfl,Nat.cast_max]
    refine max_le (hbits₀.trans (mul_le_mul_of_nonneg_right hP (by positivity))) ?_
    calc
      _ ≤ B*R^4+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ B*R^4)).le
      _ ≤ B*R^4*R := by nlinarith [mul_le_mul_of_nonneg_left hr₁ (show 0 ≤ B*R^4 by positivity)]
      _ = P*R^(C+5) := by
        unfold B
        rw [Real.rpow_add hpos,show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 hr) (by linarith)
  have htwo : (2:ℝ)^B * 2 ≤ 2^t := by
    rw [← Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0),← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ht'
  have hle : (2:ℝ)^B ≤ 2^t := by linarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) B]
  have htol : tol ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (by have hpp : 0 ≤ P := by linarith
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have htwo' : 2 ≤ (2:ℝ)^B := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hB
  refine ⟨t,ht₃,le_max_left _ _,htop,?_,hbound.trans hle,hB₁.trans hle,by linarith,
    gap (by omega : 1 ≤ t) htop hbits⟩
  exact streamWideOp hr₁ (by linarith [Nat.cast_nonneg (α:=ℝ) p]) (by linarith) hU hB ht
    (hdim.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self U 2))) (hsize.trans size₀) hmass hdegree
#print axioms streamWideBudget
end Q484.SingleCrystal
