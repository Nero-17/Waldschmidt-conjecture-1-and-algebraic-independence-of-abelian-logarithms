import Q484.Scales.Absorption
import Q484.Scales.UpperBudget
namespace Q484.SingleCrystal
open Q484.Scales Filter Module
set_option maxHeartbeats 3000000
theorem streamHalfScale {m D : ℕ → ℕ} (h : PaperScale m D) (k p : ℕ)
    {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (prime : ℕ) [hp : Fact prime.Prime]
    (Base : Type) [Field Base] [NumberField Base] :
    ∀ᶠ i in atTop,
    let U := auxU k (m i)
    let t := U^100
    let W := (m i:ℝ)*smoothR (m i)^c
    let P := precision a (m i) (D i) / 2
    let q := upperQ a (m i) (D i)
    ∀ (bits steps : ℕ) (M logCost fieldCost : ℝ), steps ≤ U → (bits:ℝ) ≤ W →
      M ≤ W → logCost ≤ W → fieldCost ≤ W →
      M ≤ 40*(precision a (m i) (D i)-P) ∧ (q:ℝ) ≤ P ∧
      ((bits:ℝ) + max (bits:ℝ) M * (p+1)) * ((steps:ℝ)+2) * (1+t) ≤ 28*P ∧
      Real.logb 2 prime * (1 + (finrank ℚ Base:ℝ) * (fieldCost + 2*q +
        (t:ℝ)*(2*bits + (steps:ℝ)*(2*bits + logCost) + 1 + fieldCost))) ≤ P := by
  let B := (finrank ℚ Base:ℝ)
  let L := Real.logb 2 prime
  filter_upwards [h.absorb k 1 101 c ha,
    h.absorb k (6*((p:ℝ)+2)) 0 0 ha,
    h.absorb k (2*(L*(1+B*10))) 0 0 ha,
    h.absorb k 12 0 0 (half_pos ha), h.m_top.eventually (U_pos k),
    h.m_top.eventually (eventually_ge_atTop 1), h.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with i hr hP hL hd hu hm hD hR
  intro U t W P q bits steps M logCost fieldCost hs hb hM hw hf
  simp only [Real.rpow_zero,mul_one] at hP hL hd
  have hU : (1:ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U from hu)
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) (Real.one_le_rpow hR hc)
  have hW0 : 0 ≤ W := by linarith
  have ht : (1:ℝ) ≤ t := by unfold t; rw [Nat.cast_pow]; exact one_le_pow₀ hU
  let X := (m i:ℝ)*(D i:ℝ)^a
  have hx : (t:ℝ)*((U:ℝ)*W) ≤ X := by
    have h' : (U:ℝ)^101 * smoothR (m i)^c ≤ (D i:ℝ)^a := by
      simpa only [one_mul,← Real.rpow_natCast,Nat.cast_ofNat] using hr
    unfold t W X
    rw [Nat.cast_pow]
    convert mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α:=ℝ) (m i)) using 1
    ring
  have hUW : W ≤ (U:ℝ)*W := le_mul_of_one_le_left hW0 hU
  have hWX := hUW.trans ((le_mul_of_one_le_left (by positivity) ht).trans hx)
  have hX := hW.trans hWX
  have hX0 := zero_le_one.trans hX
  have hq : 6*(q:ℝ) ≤ X := (upperQ_bounds (a:=a) hm hD hd).2
  have hPX : P = X*(D i:ℝ)^a / 2 := by
    unfold P precision X
    rw [mul_assoc,← Real.rpow_add (by exact_mod_cast (show 0 < D i from hD)),two_mul]
  have hsteps : (steps:ℝ) ≤ U := by exact_mod_cast hs
  have hwarp : (steps:ℝ)* (2*bits + logCost) ≤ (U:ℝ)*(3*W) :=
    (mul_le_mul_of_nonneg_left (by linarith : 2*(bits:ℝ)+logCost ≤ 3*W) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hsteps (by positivity))
  refine ⟨?_,?_,?_,?_⟩
  · have he : precision a (m i) (D i) = 2*P := by unfold P; ring
    rw [he,hPX]
    linarith [le_mul_of_one_le_right hX0 (show 1 ≤ (D i:ℝ)^a by linarith)]
  · rw [hPX]
    linarith [le_mul_of_one_le_right hX0 (show 1 ≤ (D i:ℝ)^a by linarith)]
  · have h₁ : (bits:ℝ)+max (bits:ℝ) M*(p+1) ≤ W*((p:ℝ)+2) := by
      linarith only [hb,mul_le_mul_of_nonneg_right (max_le hb hM) (show (0:ℝ) ≤ p+1 by positivity)]
    calc
      _ ≤ (W*((p:ℝ)+2)) * (3*(U:ℝ)) * (2*(t:ℝ)) := by gcongr <;> linarith
      _ = ((t:ℝ)*((U:ℝ)*W)) * (6*((p:ℝ)+2)) := by ring
      _ ≤ X*(D i:ℝ)^a := mul_le_mul hx hP (by positivity) hX0
      _ ≤ 28*P := by rw [hPX]; linarith [show 0 ≤ X*(D i:ℝ)^a by positivity]
  · have h₁ : (t:ℝ)*(2*bits+(steps:ℝ)*(2*bits+logCost)+1+fieldCost) ≤ 7*X := by
      have aux : 2*(bits:ℝ)+(steps:ℝ)*(2*bits+logCost)+1+fieldCost ≤ 7*((U:ℝ)*W) := by linarith
      linarith only [mul_le_mul_of_nonneg_left aux (Nat.cast_nonneg (α:=ℝ) t),hx]
    have hL0 : 0 ≤ L := (div_nonneg (Real.log_pos (by exact_mod_cast hp.out.one_lt)).le
      (Real.log_pos (by norm_num : (1:ℝ)<2)).le)
    calc
      _ ≤ L*(X+B*(10*X)) := by
        apply mul_le_mul_of_nonneg_left _ hL0
        exact add_le_add hX (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
      _ = X*(L*(1+B*10)) := by ring
      _ ≤ P := by rw [hPX]; linarith only [mul_le_mul_of_nonneg_left hL hX0]
#print axioms streamHalfScale
end Q484.SingleCrystal
