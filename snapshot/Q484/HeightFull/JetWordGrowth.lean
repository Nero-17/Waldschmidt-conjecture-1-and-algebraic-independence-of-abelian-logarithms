import Q484.QuantFull.TowerHeightGrowth
import Q484.Scales.IdentityScale

namespace Q484.HeightFull
open Q484.Mixed Q484.PositiveSection Q484.Scales Filter
set_option maxHeartbeats 3200000

private theorem jetWordBound (I : Type) [Fintype I] (l J d b : ℕ) (H G X R : ℝ)
    (hr : 1 ≤ R) (hx : 1 ≤ X) (hlog : Real.log X ≤ R^2)
    (hj : (J:ℝ) ≤ X) (hd : ((d+J*b:ℕ):ℝ)+1 ≤ X)
    (hh : 0 ≤ H) (hh' : H ≤ 2*X) (hg : 0 ≤ G) (hg' : G ≤ R)
    (hc : (Fintype.card I:ℝ) ≤ X)
    (hl : Real.log ((l:ℝ)+1) ≤ R)
    (ha : Real.log (((Fintype.card I:ℝ)+1)*((b:ℝ)+1)^Fintype.card I) ≤ R) :
    0 ≤ zeroWordHeight I l J d b H G ∧
    zeroWordHeight I l J d b H G + H ≤ 10 * (X*R^2) ∧
    0 ≤ Real.log ((((d+J*b:ℕ):ℝ)+1)^Fintype.card I) ∧
    Real.log ((((d+J*b:ℕ):ℝ)+1)^Fintype.card I) ≤ X*R^2 := by
  have hx0 := zero_lt_one.trans_le hx
  have hr2 : R ≤ R^2 := by nlinarith
  have x2 : X ≤ X*R^2 := le_mul_of_one_le_right hx0.le (hr.trans hr2)
  have hJ : 1 ≤ (J.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos J
  have hf : Real.log (J.factorial:ℝ) ≤ X*R^2 := by
    have h : (J.factorial:ℝ) ≤ X^J :=
      (show (J.factorial:ℝ) ≤ (J:ℝ)^J by exact_mod_cast Nat.factorial_le_pow J).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hj J)
    have h' := Real.log_le_log (zero_lt_one.trans_le hJ) h
    rw [Real.log_pow] at h'
    exact h'.trans (mul_le_mul hj hlog (Real.log_nonneg hx) hx0.le)
  have hl' : Real.log (((l:ℝ)+1)^J) ≤ X*R^2 := by
    rw [Real.log_pow]
    exact mul_le_mul hj (hl.trans hr2) (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))) hx0.le
  have hp : 1 ≤ ((Fintype.card I:ℝ)+1)*((b:ℝ)+1)^Fintype.card I :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _)) (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have hpoly (u : ℕ) (hu : (u:ℝ)+1 ≤ X) :
      Real.log (((u:ℝ)+1)^Fintype.card I) ≤ X*R^2 := by
    rw [Real.log_pow]
    exact mul_le_mul hc ((Real.log_le_log (by positivity) hu).trans hlog)
      (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))) hx0.le
  have hd' := hpoly d ((add_le_add_left (Nat.cast_le.mpr (Nat.le_add_right d (J*b))) _).trans hd)

  have hmain : (J:ℝ) * (G + Real.log ((((Fintype.card I:ℝ)+1)*((b:ℝ)+1)^Fintype.card I) *
      (((d+J*b:ℕ):ℝ)+1))) ≤ 3*(X*R^2) := by
    rw [Real.log_mul (zero_lt_one.trans_le hp).ne' (by positivity)]
    refine (mul_le_mul_of_nonneg_left (show G + (Real.log (((Fintype.card I:ℝ)+1)*((b:ℝ)+1)^Fintype.card I) + Real.log (((d+J*b:ℕ):ℝ)+1)) ≤ 3*R^2 by
      linarith only [hg',ha,(Real.log_le_log (by positivity) hd).trans hlog,hr2])
      (Nat.cast_nonneg J)).trans ?_
    exact (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 3*R^2)).trans (by apply le_of_eq; ring)
  refine ⟨?_,?_,Real.log_nonneg (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))),hpoly _ hd⟩
  · unfold zeroWordHeight
    exact add_nonneg (add_nonneg (add_nonneg
      (add_nonneg hh (Real.log_nonneg (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))))
      (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hg
        (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hp (le_add_of_nonneg_left (Nat.cast_nonneg _)))))))
      (Real.log_nonneg hJ)) (Real.log_nonneg (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))))
  · unfold zeroWordHeight
    linarith only [hh',x2,hd',hmain,hf,hl']

theorem jetWordGrowth (I : Type) [Fintype I] (l b w : ℕ) {G : ℝ} (hG : 0 ≤ G) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let J := jetOrder m
    let X := (m:ℝ) * R^(w+44)
    ∀ (d : ℕ) (H : ℝ), (d:ℝ) ≤ (m:ℝ) * R^w → 0 ≤ H → H ≤ (m:ℝ) * R^w →
    let D := d+J*b
    let M := zeroWordHeight I l J d b H G
    let C := Real.log (((D:ℝ)+1)^Fintype.card I)
    0 ≤ M ∧ 0 ≤ C ∧ M+H+C ≤ 11*(X*R^2) ∧ (D:ℝ) ≤ X ∧ (J:ℝ) ≤ X := by
  obtain ⟨aux,scale⟩ := PaperScale.identity_scale
  let ht := smooth_top
  filter_upwards [letterLogSmooth, scale.jet_order,
    eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop 12), ht.eventually (eventually_ge_atTop (b:ℝ)),
    ht.eventually (eventually_ge_atTop G), ht.eventually (eventually_ge_atTop (Fintype.card I:ℝ)),
    ht.eventually (eventually_ge_atTop (Real.log ((l:ℝ)+1))),
    ht.eventually (eventually_ge_atTop (Real.log (((Fintype.card I:ℝ)+1)*((b:ℝ)+1)^Fintype.card I))),
    ht.eventually (eventually_ge_atTop (((w+44:ℕ):ℝ)+1))]
    with m hlog hj hm hr hb hg hc hl ha hex
  intro R J X d H hd₀ hh hH D M C
  have hR : 12 ≤ R := hr
  have hr1 : 1 ≤ R := by linarith
  have hr0 := zero_lt_one.trans_le hr1
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 := zero_lt_one.trans_le hm1
  let Z := (m:ℝ) * R^(w+43)
  have hz1 : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hr1)
  have hzx : Z*R = X := by unfold Z X; rw [mul_assoc, ← pow_succ]
  have hzx' : Z ≤ X := hzx ▸ le_mul_of_one_le_right (zero_le_one.trans hz1) hr1
  have hxr : R ≤ X := hzx ▸ le_mul_of_one_le_left hr0.le hz1
  have hx1 := hr1.trans hxr
  have hlogx : Real.log X ≤ R^2 := by
    unfold X
    rw [Real.log_mul hm0.ne' (by positivity), Real.log_pow]
    have h : Real.log (m:ℝ) ≤ R := hlog
    have he : ((w+44:ℕ):ℝ)+1 ≤ R := hex
    linarith only [h,mul_le_mul_of_nonneg_right he hr0.le,
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr0)
        (Nat.cast_nonneg (α:=ℝ) (w+44)), Nat.cast_nonneg (α:=ℝ) (w+44)]
  have hd : (m:ℝ)*R^(w) ≤ Z :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by omega : w ≤ w+43)) hm0.le
  have hd' : (d:ℝ) ≤ Z := hd₀.trans hd
  have hj' : (J:ℝ) ≤ (m:ℝ)*R^41 := by
    refine hj.2.trans ?_
    change 2 * (m:ℝ) * R^40 ≤ (m:ℝ)*R^41
    rw [show 2 * (m:ℝ) * R^40 = (m:ℝ)*R^40*2 by ring, pow_succ R 40, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith : 2 ≤ R) (by positivity)
  have hjz : (J:ℝ) ≤ Z := hj'.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by omega : 41 ≤ w+43)) hm0.le)
  have hjb : (J:ℝ)*b ≤ Z := by
    refine (mul_le_mul hj' (show (b:ℝ) ≤ R from hb) (by positivity) (by positivity)).trans ?_
    rw [mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by omega : 42 ≤ w+43)) hm0.le
  have hsum : ((d+J*b:ℕ):ℝ)+1 ≤ X := by
    push_cast
    rw [← hzx]
    linarith only [hd',hjb,hz1,mul_le_mul_of_nonneg_left hR (zero_le_one.trans hz1)]
  have hh' : H ≤ 2*X := (hH.trans (hd.trans hzx')).trans (by linarith only [hx1])
  obtain ⟨hn,hw,hnl,hw'⟩ := jetWordBound I l J d b H G X R hr1 hx1 hlogx
    (hjz.trans hzx') hsum hh hh' hG hg ((show (Fintype.card I:ℝ) ≤ R from hc).trans hxr) hl ha
  refine ⟨hn,hnl,?_,(le_add_of_nonneg_right zero_le_one).trans hsum,hjz.trans hzx'⟩
  unfold M C D
  linarith only [hw,hw']

#print axioms jetWordGrowth
end Q484.HeightFull
