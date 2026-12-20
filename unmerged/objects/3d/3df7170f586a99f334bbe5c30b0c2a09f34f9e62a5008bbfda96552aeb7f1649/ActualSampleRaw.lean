import Q484.HeightGrid.Contract
import Q484.Scales.Paper

namespace Q484.Signed
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Scales Filter
open scoped Classical
set_option maxHeartbeats 2500000

private theorem rawPower {A W : ℝ} {n : ℕ}
    (h : A*(n:ℝ) ≤ W) : ((2:ℝ)^A)^n ≤ (2:ℝ)^W := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem actualSampleRaw {I J Y : Type} [Fintype I] [Fintype J]
    [Fintype (Col I J)] [Fintype Y] {len r : ℕ} {ρ P E t wave : ℝ}
    (hρ : 3 ≤ ρ) (hP : 1 ≤ P*ρ^E) (hlen : (len:ℝ) ≤ ρ) (hr : (r:ℝ) ≤ ρ)
    (hwave : wave ≤ 2^(P*ρ^E))
    (hY : (Fintype.card Y:ℝ) ≤ 2^(P*ρ^E))
    (hcol : (Fintype.card (Col I J):ℝ) ≤ 2^(P*ρ^E)) :
    let W := P*ρ^(max (E+3) t)
    let R := (2:ℝ)^W
    let B := (2:ℝ)^(P*ρ^E)
    let δ := (2:ℝ)^(-2*(W*ρ^2))
    let pairs : Finset (Y × Y) := Finset.univ
    (Fintype.card Y:ℝ) ≤ R ∧ wave ≤ R ∧ B ≤ R ∧
    wave * (B * (max 1 ((Fintype.card Y:ℝ) * (pairs.card * (B * 1))))^len) + B + δ ≤ R ∧
    (Fintype.card (Word I J r):ℝ) *
      ((Fintype.card (Col I J):ℝ)^(2*r) * B^(2*r) * B * (B*B)) ≤ R := by
  intro W R B δ pairs
  have hρ' : 1 ≤ ρ := by linarith
  have hρ₀ : 0 < ρ := by linarith
  have hA : 0 < P*ρ^E := zero_lt_one.trans_le hP
  have hP' : 0 < P := pos_of_mul_pos_left hA (Real.rpow_nonneg hρ₀.le _)
  have hB : 2 ≤ B := by simpa [B] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hP
  have hB₁ : 1 ≤ B := by linarith
  have hB₀ : 0 ≤ B := by linarith
  have hW : P*ρ^E*ρ^3 ≤ W := by
    rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hρ₀]
    push_cast
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hρ'
      (le_max_left _ _)) hP'.le
  have hmajor (n : ℕ) (hn : (n:ℝ) ≤ 6*ρ+4) : B^n ≤ R := by
    apply rawPower
    refine (mul_le_mul_of_nonneg_left ?_ hA.le).trans hW
    have hs : 9 ≤ ρ^2 := by nlinarith
    exact hn.trans (by nlinarith [mul_le_mul_of_nonneg_left hs hρ₀.le])
  have hBR : B ≤ R := by simpa using hmajor 1 (by push_cast; linarith)
  refine ⟨hY.trans hBR, hwave.trans hBR, hBR, ?_, ?_⟩
  · have hpair : (pairs.card:ℝ) ≤ B^2 := by
      simp only [pairs, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, sq]
      exact mul_self_le_mul_self (Nat.cast_nonneg _) hY
    have hbase : max 1 ((Fintype.card Y:ℝ) * (pairs.card * (B * 1))) ≤ B^4 := by
      refine max_le (one_le_pow₀ hB₁) ?_
      rw [mul_one]
      exact (mul_le_mul hY (mul_le_mul_of_nonneg_right hpair hB₀) (by positivity) hB₀).trans
        (by exact le_of_eq (by ring))
    have hδ : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by unfold W; exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    have hmain : wave * (B * (max 1 ((Fintype.card Y:ℝ) * (pairs.card * (B * 1))))^len)
        ≤ B^(4*len+2) := by
      refine (mul_le_mul hwave (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hbase len) hB₀)
        (by positivity) hB₀).trans ?_
      rw [pow_add, pow_mul]
      exact le_of_eq (by ring)
    have hsmall : B ≤ B^(4*len+2) := le_self_pow₀ hB₁ (by omega)
    refine (add_le_add (add_le_add hmain hsmall) (hδ.trans (hB₁.trans hsmall))).trans ?_
    refine le_trans ?_ (hmajor (4*len+2+2) (by push_cast; linarith))
    rw [pow_add B (4*len+2)]
    have hthree : 3 ≤ B^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hthree (pow_nonneg hB₀ (4*len+2))]
  · simp only [Word, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    refine le_trans ?_ (hmajor (2*r+(2*r+2*r+1+2)) (by push_cast; linarith))
    rw [pow_add, pow_add B (2*r+2*r+1), pow_add B (2*r+2*r), pow_add B (2*r), pow_one, sq]
    gcongr

end Q484.Signed
