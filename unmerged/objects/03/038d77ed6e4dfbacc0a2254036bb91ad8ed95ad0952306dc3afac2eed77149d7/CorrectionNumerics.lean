import Q484.Local.SampledLetterBounds
import Q484.MixedFull.JetRowCosts

namespace Q484.Mixed
open Q484.Local
set_option maxHeartbeats 2500000

theorem correctionArchBound (n c : ℕ) (a A arch : ℝ) (ha : 0 ≤ a)
    (hslot : 1 + c * (((n : ℝ)+1)^c * (((n : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (h : a+A ≤ arch) :
    (2:ℝ)^a + c * (((n:ℝ)+1)^c * ((2:ℝ)^a * ((n:ℝ)+1)^c + 1)) ≤ (2:ℝ)^arch := by
  have ha' := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) ha
  calc
    _ ≤ (2:ℝ)^a + c * (((n:ℝ)+1)^c * ((2:ℝ)^a * ((n:ℝ)+1)^c + (2:ℝ)^a)) := by gcongr
    _ = (2:ℝ)^a * (1 + c * (((n : ℝ)+1)^c * (((n : ℝ)+1)^c + 1))) := by ring
    _ ≤ (2:ℝ)^a * (2:ℝ)^A := mul_le_mul_of_nonneg_left hslot (by positivity)
    _ = (2:ℝ)^(a+A) := (Real.rpow_add (by norm_num : (0:ℝ)<2) a A).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem correctionNumerics (n c : ℕ) (capacity Hbudget recvHeight aMax Z cost recv arch : ℝ)
    (hZ : 1 ≤ Z)
    (hcap : capacity ≤ (Z-1) * Real.log 2)
    (hb : Hbudget ≤ Z) (hr : recvHeight ≤ Z)
    (ha : 0 ≤ aMax) (ha' : aMax ≤ Z)
    (hslot : 1 + c * (((n : ℝ)+1)^c * (((n : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ Z)
    (hfac : Real.log ((n.factorial : ℝ) ^ c) / Real.log 2 ≤ Z)
    (hc : 4 * Z * Real.log 2 ≤ cost) (hrc : 2 * Z ≤ recv) (hac : 2 * Z ≤ arch) :
    ∃ B : ℕ, capacity ≤ B * Real.log 2 ∧
    (B + Hbudget + Real.log ((n.factorial : ℝ) ^ c) / Real.log 2 + Z) * Real.log 2 ≤ cost ∧
    max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (n.factorial : ℝ)^c) ≤ (2:ℝ)^recv ∧
    (2:ℝ)^aMax + c * (((n:ℝ)+1)^c * ((2:ℝ)^aMax * ((n:ℝ)+1)^c + 1)) ≤ (2:ℝ)^arch := by
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hlo : Z-1 ≤ (⌊Z⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one Z]
  have hhi : (⌊Z⌋₊:ℝ) ≤ Z := Nat.floor_le (by linarith)
  refine ⟨⌊Z⌋₊,hcap.trans (mul_le_mul_of_nonneg_right hlo hlog.le),?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith) hlog.le).trans hc
  · exact correctedRateBound _ _ _ _ _ (by linarith) (by linarith)
  · exact correctionArchBound _ _ _ _ _ ha hslot (by linarith)

#print axioms correctionNumerics
end Q484.Mixed

