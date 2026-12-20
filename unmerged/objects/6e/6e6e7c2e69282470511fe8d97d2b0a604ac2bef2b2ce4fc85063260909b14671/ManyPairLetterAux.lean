import Q484.HeightFull.ChosenJointRightScale
import Q484.JointCrystal.ManyPairSymbolicScale
namespace Q484.JointCrystal
open Q484.Stopping Q484.Scales Q484.Smooth Q484.Compression Q484.Upper Filter
open scoped Classical
set_option maxHeartbeats 1800000

theorem manyPairLetterAux {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 0 < k) (d : ℕ) {a c : ℝ} (ha : 0 ≤ a) (hc : 44 ≤ c)
    (fixed w : ℕ) (C : ℝ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R := smoothR m
    let β := Fin ⌈X m ^ 3⌉₊
    let P := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let T := jetOrder m + (collapsedFull P (Fin k → β)).card*(m-1)
    let B := precision a m (deg i)*R^c
    8 ≤ R ∧
    (Fintype.card ↥(allSelections (Fin k) (β × Fin d)):ℝ) ≤ (2:ℝ)^R ∧
    (Fintype.card (P ⊕ (Fin k → β)):ℝ) ≤ (2:ℝ)^R ∧
    C ≤ (2:ℝ)^R ∧ (fixed:ℝ) ≤ R ∧
    1+((m*⌈R⌉₊^(k+65):ℕ):ℝ) ≤ (2:ℝ)^R ∧
    (Fintype.card (Fin k × β):ℝ) ≤ R ∧ (w:ℝ) ≤ R ∧
    (T:ℝ) ≤ B ∧
    ∀ Y L : ℕ, Y ≤ 2^(auxU k m) → (L:ℝ) ≤ precision a m (deg i)*R^(c-1) →
      (Y:ℝ) ≤ (2:ℝ)^B ∧ ((max L (T*fixed):ℕ):ℝ)+2 ≤ B ∧
      ((max L (T*fixed):ℕ):ℝ)+1 ≤ (2:ℝ)^R := by
  have ht := smooth_top.comp scale.m_top
  filter_upwards [target_rows_real scale hk,
    nodeSelectionScale scale (Fin d) k zero_lt_one zero_lt_one,
    nodeSelectionScale scale (Fin 1) k zero_lt_one zero_lt_one,
    ht.eventually (eventually_ge_atTop (20+|C|+fixed+w)),
    scale.precision_square a c,scale.precision_square 0 ((2*(k+65):ℕ):ℝ),
    scale.m_top.eventually (grid_size hk 3),scale.m_top.eventually (eventually_ge_atTop 2),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (scale.U_R k 1 zero_lt_one).def (show (0:ℝ) < 1 by norm_num)] with i hn ha₁ hf hr hs hs₀ hg hm hD hu
  intro m R β P T B
  change 20+|C|+(fixed:ℝ)+w ≤ R at hr
  have hr8 : 8 ≤ R := by linarith [abs_nonneg C]
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  have hfixed : (fixed:ℝ) ≤ R := by linarith [abs_nonneg C]
  have hm2 : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm1 : 1 ≤ (m:ℝ) := by linarith
  have hprec : (m:ℝ) ≤ precision a m (deg i) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow (by exact_mod_cast hD) (by positivity))
  have hu' : (auxU k m:ℝ) ≤ R := by
    simpa only [Real.rpow_one,Real.norm_eq_abs,Nat.abs_cast,one_mul,abs_of_pos (smoothR_pos _)] using hu
  have hg' : (m:ℝ)^3 ≤ (2:ℝ)^R := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu')
    rw [Real.rpow_natCast]
    exact_mod_cast hg
  have htwo : 2*R ≤ (2:ℝ)^R := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    have hh : 2*R ≤ (1+Real.log 2*(R/2))^2 := by
      have hl : 2/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have he : 1+R/3 ≤ 1+Real.log 2*(R/2) := by nlinarith
      exact (show 2*R ≤ (1+R/3)^2 by nlinarith [sq_nonneg (R-20),abs_nonneg C]).trans
        (pow_le_pow_left₀ (by positivity) he 2)
    rw [show Real.log 2*R = 2*(Real.log 2*(R/2)) by ring,Real.exp_two_mul]
    refine hh.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    simpa only [add_comm] using Real.add_one_le_exp (Real.log 2*(R/2))
  have ha' : (Fintype.card ↥(allSelections (Fin k) (β × Fin d)):ℝ) ≤ R := by
    simpa only [Real.rpow_one] using ha₁.1
  have hf' : (Fintype.card (Fin k → β):ℝ) ≤ R := by
    have h := (Nat.cast_le (α:=ℝ)).mpr
      (Finset.card_le_univ (fullSelectionIndices (Fin k) (β × Fin 1)))
    rw [card_fullSelectionIndices,Fintype.card_prod,Fintype.card_fin 1,mul_one] at h
    rw [Fintype.card_fun]
    exact h.trans (by simpa only [Real.rpow_one] using hf.1)
  have hj : ((m*⌈R⌉₊^(k+65):ℕ):ℝ) ≤ (m:ℝ)^2 := by
    rw [Nat.cast_mul,Nat.cast_pow]
    have hceil : (⌈R⌉₊:ℝ) ≤ R^2 := (Nat.ceil_lt_add_one hr0.le).le.trans (by nlinarith)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil _) (Nat.cast_nonneg _)).trans ?_
    rw [← pow_mul]
    simpa only [precision,mul_zero,Real.rpow_zero,mul_one,Real.rpow_natCast] using hs₀
  have hm3 : (m:ℝ)^2+1 ≤ (m:ℝ)^3 := by nlinarith [mul_le_mul_of_nonneg_right hm2 (sq_nonneg (m:ℝ))]
  have h41 : (m:ℝ)*R^42 ≤ precision a m (deg i)*R^(c-1) := by
    exact mul_le_mul hprec (by rw [← Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_le hr1; push_cast; linarith)
      (by positivity) (by linarith)
  have ht₀ : (T:ℝ) ≤ (m:ℝ)*R^42 := by
    simp only [T,jetOrder,collapsedFull,Finset.card_map,Finset.card_univ,Nat.cast_add,Nat.cast_mul]
    have h1 : 1 ≤ (m:ℝ)*R^40 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hr1)
    have h2 : R ≤ R^40 := by simpa only [pow_one] using pow_le_pow_right₀ hr1 (by decide : 1 ≤ 40)
    have h3 := mul_le_mul (hf'.trans h2) (Nat.cast_le.mpr (Nat.sub_le m 1)) (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left (show 3 ≤ R^2 by nlinarith) (show 0 ≤ (m:ℝ)*R^40 by positivity)
    linarith only [h1,h3,h4,Nat.ceil_lt_add_one (show 0 ≤ (m:ℝ)*R^40 by positivity)]
  have hh : (m:ℝ)*R^43+2 ≤ B := by
    have h44 : (m:ℝ)*R^44 ≤ B := mul_le_mul hprec (by
      rw [← Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_le hr1; exact_mod_cast hc) (by positivity) (by linarith)
    linarith only [h44,mul_le_mul_of_nonneg_left hr8 (show 0 ≤ (m:ℝ)*R^43 by positivity),
      one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hr1 (n:=43))]
  have hR : R ≤ B := by
    have h : R ≤ R^43 := by simpa only [pow_one] using pow_le_pow_right₀ hr1 (by decide : 1 ≤ 43)
    linarith [h.trans (le_mul_of_one_le_left (by positivity) hm1)]
  refine ⟨hr8,by linarith,?_,by linarith [le_abs_self C],hfixed,by linarith,hn,
    by linarith [abs_nonneg C],?_,?_⟩
  · rw [Fintype.card_sum,Nat.cast_add]
    exact (add_le_add ((Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)).trans ha') hf').trans (by linarith)
  · linarith [mul_le_mul_of_nonneg_left hr1 (show 0 ≤ (m:ℝ)*R^42 by positivity)]
  change B ≤ (m:ℝ)^2 at hs
  intro Y L hy hl
  have hmax : ((max L (T*fixed):ℕ):ℝ)+2 ≤ B := by
    rw [Nat.cast_max,Nat.cast_mul,max_add_add_right]
    apply max_le
    · have h₁ : 1 ≤ precision a m (deg i)*R^(c-1) := by
        exact one_le_mul_of_one_le_of_one_le (hm1.trans hprec) (Real.one_le_rpow hr1 (by linarith))
      have heq : B = precision a m (deg i)*R^(c-1)*R := by
        unfold B
        rw [mul_assoc,← Real.rpow_add_one hr0.ne',sub_add_cancel]
      linarith only [hl,h₁,heq,mul_le_mul_of_nonneg_left hr8 (zero_le_one.trans h₁)]
    · linarith only [hh,mul_le_mul ht₀ hfixed (Nat.cast_nonneg _) (by positivity)]
  refine ⟨?_,hmax,(show ((max L (T*fixed):ℕ):ℝ)+1 ≤ (m:ℝ)^2+1 by linarith).trans (hm3.trans hg')⟩
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (hu'.trans hR))
  rw [Real.rpow_natCast]
  exact_mod_cast hy

#print axioms manyPairLetterAux
end Q484.JointCrystal
