import Q484.CompareFull.HeightScale

namespace Q484.JointCrystal
open Q484.Scales Q484.Smooth Filter
set_option maxHeartbeats 2000000

theorem manyDyadicBitsBound {U : ℕ} {W budget A : ℝ}
    (hu : 1024 ≤ (U:ℝ)) (ha : (U:ℝ)^400 ≤ A)
    (hw : W ≤ A) (hb : budget ≤ A) :
    (gridBits U ⌊W⌋₊ ⌈budget⌉₊ : ℝ) ≤ 32*A*(U:ℝ)^3 := by
  have hu1 : 1 ≤ (U:ℝ) := by linarith
  have huA : (U:ℝ) ≤ A := by
    simpa only [pow_one] using (pow_le_pow_right₀ hu1 (by decide : 1 ≤ 400)).trans ha
  have hf : (⌊W⌋₊:ℝ) ≤ A := by
    rcases le_total 0 W with h|h
    · exact (Nat.floor_le h).trans hw
    · rw [Nat.floor_of_nonpos h, Nat.cast_zero]
      linarith
  have hc : (⌈budget⌉₊:ℝ) ≤ A+1 :=
    (Nat.cast_le.mpr (Nat.ceil_mono hb)).trans (Nat.ceil_lt_add_one (by linarith : 0 ≤ A)).le
  have hM : (gridM U ⌊W⌋₊ : ℝ) ≤ 2*A := by
    unfold gridM
    push_cast
    linarith
  have hT : (gridT U ⌈budget⌉₊ : ℝ) ≤ 4*A := by
    unfold gridT
    push_cast
    linarith
  have hp : (gridP U ⌊W⌋₊ : ℝ) ≤ 7*A*(U:ℝ)^3 := by
    unfold gridP
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hA := le_mul_of_one_le_right (by linarith : 0 ≤ A) (one_le_pow₀ hu1 (n := 3))
  unfold gridBits
  push_cast
  linarith

theorem manyDyadicBits {seq deg : ℕ → ℕ} (paper : PaperScale seq deg)
    {k : ℕ} (hk : 2 ≤ k) {C r : ℝ} (hC : 0 ≤ C) (hr₀ : C+1 ≤ r) :
    ∀ᶠ i in atTop,
    let m := seq i
    let U := auxU k m
    let R := smoothR m
    ∀ (W logCost : ℝ), W ≤ (m:ℝ)*R^C → logCost ≤ (m:ℝ)*R^C →
      W ≤ (m:ℝ)*R^r ∧ logCost ≤ (m:ℝ)*R^r ∧
      (gridBits U ⌊W⌋₊ ⌈logCost⌉₊ : ℝ) ≤ (m:ℝ)*R^r := by
  filter_upwards [paper.grid_scales (by omega : 0 < k), paper.precision_square 0 1,
    paper.m_top.eventually (eventually_ge_atTop 1)] with i hg hs hm
  intro m U R W logCost hw hb
  let bits₀ := gridBits U ⌊W⌋₊ ⌈logCost⌉₊
  obtain ⟨hu,_,hr,_,_,_,hup⟩ := hg
  rw [gridY_cube] at hr hup
  have hR : 1 ≤ R := hr
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hRm : R ≤ (m:ℝ) := by
    apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < m)
    simpa only [precision, mul_zero, Real.rpow_zero, mul_one, Real.rpow_one, pow_two] using hs
  have hu' : 1024 ≤ (U:ℝ) := by exact_mod_cast hu
  have hu1 : 1 ≤ (U:ℝ) := by linarith
  let A := (m:ℝ)*R^C
  have hA : 0 ≤ A := by unfold A; positivity
  have huA : (U:ℝ)^400 ≤ A :=
    (pow_le_pow_right₀ hu1 (by decide : 400 ≤ 1203)).trans
      (hup.trans (hRm.trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
        (Real.one_le_rpow hR hC))))
  have huR : 32*(U:ℝ)^3 ≤ R := by
    refine (mul_le_mul_of_nonneg_right (by linarith : 32 ≤ (U:ℝ)) (by positivity : 0 ≤ (U:ℝ)^3)).trans ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ hu1 (by decide : 4 ≤ 1203)).trans hup
  have hbits : (bits₀:ℝ) ≤ A*R := by
    refine (manyDyadicBitsBound hu' huA hw hb).trans ?_
    rw [mul_comm 32 A, mul_assoc]
    exact mul_le_mul_of_nonneg_left huR hA
  have he : (m:ℝ)*R^(C+1) = A*R := by
    rw [Real.rpow_add hR0,Real.rpow_one,← mul_assoc]
  have hx : A ≤ A*R := le_mul_of_one_le_right hA hR
  have htop : A*R ≤ (m:ℝ)*R^r := he.ge.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR hr₀) (Nat.cast_nonneg _))
  exact ⟨hw.trans (hx.trans htop), hb.trans (hx.trans htop), hbits.trans htop⟩

#print axioms manyDyadicBitsBound
#print axioms manyDyadicBits
end Q484.JointCrystal
