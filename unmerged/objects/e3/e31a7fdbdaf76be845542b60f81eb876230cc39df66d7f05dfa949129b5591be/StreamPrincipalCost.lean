import Q484.SingleCrystal.StreamHalfScale
import Q484.CompareFull.HeightScale
namespace Q484.SingleCrystal
open Q484.Scales Q484.Smooth Filter Module
set_option maxHeartbeats 2000000
private theorem streamCostBits {U : ℕ} {W budget A : ℝ}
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

theorem streamPrincipalCost {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 2 ≤ k) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (prime : ℕ) [Fact prime.Prime] (Base : Type) [Field Base] [NumberField Base] :
    ∀ᶠ i in atTop,
    let m := seq i
    let U := auxU k m
    let R := smoothR m
    let P := precision a m (deg i) / 2
    let q := upperQ a m (deg i)
    ∀ (bits : ℕ) (W localM logCost fieldCost : ℝ),
    let bits₀ := gridBits U ⌊W⌋₊ ⌈logCost⌉₊
    bits ≤ U → W ≤ (m:ℝ)*R^C → localM ≤ (m:ℝ)*R^C → logCost ≤ (m:ℝ)*R^C →
    fieldCost ≤ (m:ℝ)*R^C →
    (q:ℝ) ≤ P ∧
    ((bits₀:ℝ) + max (bits₀:ℝ) localM * (((k*(3*2^k):ℕ):ℝ)+1)) * ((bits:ℝ)+2) * (1+(U^100:ℕ)) ≤ 28*P ∧
    Real.logb 2 prime * (1 + (finrank ℚ Base:ℝ) * (fieldCost + 2*q +
      ((U^100:ℕ):ℝ)*(2*bits₀ + (bits:ℝ)*(2*bits₀ + logCost) + 1 + fieldCost))) ≤ P := by
  filter_upwards [scale.grid_scales (by omega : 0 < k), scale.precision_square 0 1,
    scale.m_top.eventually (eventually_ge_atTop 1),
    streamHalfScale scale k (k*(3*2^k)) ha (by linarith : 0 ≤ C+1) prime Base] with i hg hs hm hhalf
  intro m U R P q bits W localM logCost fieldCost bits₀ hn hw hl hb hf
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
    refine (streamCostBits hu' huA hw hb).trans ?_
    rw [mul_comm 32 A, mul_assoc]
    exact mul_le_mul_of_nonneg_left huR hA
  have he : (m:ℝ)*R^(C+1) = A*R := by
    rw [Real.rpow_add hR0,Real.rpow_one,← mul_assoc]
  have hx : A ≤ A*R := le_mul_of_one_le_right hA hR
  exact (hhalf bits₀ bits localM logCost fieldCost hn (hbits.trans_eq he.symm)
    ((hl.trans hx).trans_eq he.symm) ((hb.trans hx).trans_eq he.symm) ((hf.trans hx).trans_eq he.symm)).2
#print axioms streamPrincipalCost
end Q484.SingleCrystal
