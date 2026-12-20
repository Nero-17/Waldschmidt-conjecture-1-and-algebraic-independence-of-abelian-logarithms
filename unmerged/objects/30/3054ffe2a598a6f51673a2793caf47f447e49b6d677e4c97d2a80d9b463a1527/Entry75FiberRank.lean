import Q484.JointCrystal.Entry75JinDigits
import Q484.Katz.Entry77MinorPackActual
namespace Q484.Katz
open Filter Q484.Smooth Q484.Scales Q484.MovingCompare Q484.Upper
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem entry75FiberRank {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) {j : ℕ} (hj : 0 < j) :
    ∀ᶠ i in atTop,
    let M := seq i
    let R := smoothR M
    let A := auxU j M
    let N := M^j
    let x := gridY M
    let s := gridS j M
    ∀ {n H D : ℕ}, 0 < n → 0 < H → D = N^n * H →
    (((waveIndices x).card*(j*(3*2^j))*(8*A^500) : ℕ):ℝ) ≤ R^3 →
    let rank := coordinateRank H n N s x ((D:ℝ)/R^10)
    let loss := ⌊(D:ℝ)/R^30⌋₊
    rank + (waveIndices x).card * (j * (3 * 2^j) * (j*loss)) ≤ D/(2*A^500) := by
  have small := (scale.U_R j ((500:ℕ):ℝ) (show (0:ℝ) < 1/4 by norm_num)).def
    (show (0:ℝ) < 1/4 by norm_num)
  filter_upwards [scale.grid_dyadic hj, scale.grid_original j, scale.grid_scales hj,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (j:ℝ)),
    scale.m_top.eventually (eventually_gt_atTop 0), small] with i hd hg hu hr hm he
  intro M R A N x s n H D hn hH hD hscale rank loss
  have hA : 0 < A := lt_of_lt_of_le (by decide : 0 < 1024) hu.1
  have hR : 1 ≤ R := (show (1:ℝ) ≤ j by exact_mod_cast hj).trans hr
  have hp : 0 < R := smoothR_pos M
  have hN : 0 < N := pow_pos hm _
  have hd' : (N:ℝ) ≤ D := by
    have he' : N ≤ N^n := by simpa only [pow_one] using Nat.pow_le_pow_right hN hn
    exact_mod_cast he'.trans (hD ▸ Nat.le_mul_of_pos_right _ hH : N^n ≤ D)
  have hcard : (H:ℝ)*(N:ℝ)^n ≤ D := by
    exact_mod_cast (show H*N^n ≤ D by rw [hD,mul_comm])
  have hz : 2*gridZ M ≤ (D:ℝ) := by
    have ht : 16*gridZ M*(2:ℝ)^s ≤ (N:ℝ) := by simpa only [N,M,s,Nat.cast_pow] using hd.1
    have hzp : 1 ≤ gridZ M := hu.2.2.2.2.1
    have hb := le_mul_of_one_le_right (show 0 ≤ 16*gridZ M by linarith)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := s))
    linarith only [hb,hzp,ht,hd']
  have hz' : 4*(A:ℝ)^500 ≤ gridZ M := by
    have hpos := smoothR_pos (seq i)
    simp only [Real.rpow_natCast,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) (auxU j (seq i))) 500),
      abs_of_nonneg (Real.rpow_nonneg hpos.le (1/4:ℝ))] at he
    unfold A gridZ M
    linarith
  have h₁ : (rank:ℝ) ≤ D/(4*(A:ℝ)^500) :=
    (coordinate_original (Nat.cast_pos.mpr hA) hn hcard hz hR hg.1 hg.2 (by simpa only [N,M,s,Nat.cast_pow] using hd.2)).1.trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hz')
  let w := (waveIndices x).card * (j * (3 * 2^j))
  have hw : (w:ℝ)*(8*(A:ℝ)^500) ≤ R^3 := by
    change ((w*(8*A^500) : ℕ):ℝ) ≤ R^3 at hscale
    push_cast at hscale
    exact hscale
  have h₂ : (w:ℝ) * ((j:ℝ)*(loss:ℝ)) ≤ D/(4*(A:ℝ)^500) := by
    have hl : (loss:ℝ) ≤ D/R^30 := Nat.floor_le (by positivity)
    have hw' : (w:ℝ)*(4*(A:ℝ)^500) ≤ R^3 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 8)
        (by positivity : 0 ≤ (A:ℝ)^500)) (Nat.cast_nonneg w)).trans hw
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = (w:ℝ)*(4*(A:ℝ)^500)*j*loss := by ring
      _ ≤ R^3*R*(D/R^30) := mul_le_mul (mul_le_mul hw' hr (by positivity) (by positivity)) hl
        (by positivity) (by positivity)
      _ ≤ D := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm (D:ℝ),← pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (by decide)) (by positivity)
  rw [← mul_assoc (waveIndices x).card, Nat.le_div_iff_mul_le (by positivity)]
  have sum : (rank:ℝ) + w*(j*(loss:ℝ)) ≤ D/(2*(A:ℝ)^500) := by
    refine (add_le_add h₁ h₂).trans (le_of_eq ?_)
    field_simp
    <;> ring
  rw [le_div_iff₀ (by positivity)] at sum
  exact_mod_cast sum

#print axioms entry75FiberRank
end Q484.Katz
