import Q484.MixedFull.TrueVectorJoint
import Q484.PositiveSection.LetterAbsorb
import Q484.Scales.Absorption

namespace Q484.QuantTheta
open Q484.Mixed Q484.PositiveSection Q484.Scales Filter
set_option maxHeartbeats 4000000

private theorem wordBound (I : Type) [Fintype I] (l J d b : ℕ) (H G X R : ℝ)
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



theorem towerHeightGrowth (ρ : Type) [Fintype ρ] {m aux : ℕ → ℕ} (scale : PaperScale m aux)
    (dim l b d₀ w : ℕ) {G : ℝ} (hG : 0 ≤ G) :
    ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let d := ⌊(m j:ℝ)*R^(d₀+3)⌋₊
    let J := jetOrder (m j)
    let H₀ := 2*((m j:ℝ)*R^(d₀+3))
    ∀ B₀ : ℝ, 0 ≤ B₀ → B₀ ≤ R^w →
    0 ≤ trueVectorCost ρ dim l J d b H₀ G B₀ ∧
    trueVectorCost ρ dim l J d b H₀ G B₀ ≤ (m j:ℝ)*R^(d₀+w+55) ∧
    zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) l J d b H₀ G + H₀ ≤ (m j:ℝ)*R^(d₀+w+55) ∧
    zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) l J d b H₀ G ≤ (m j:ℝ)*R^(d₀+w+55) := by
  let I := Unit ⊕ (Option (Fin dim) × ρ)
  have ht := smooth_top.comp scale.m_top
  filter_upwards [scale.m_top.eventually letterLogSmooth, scale.jet_order,
    scale.m_top.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop 12), ht.eventually (eventually_ge_atTop (b:ℝ)),
    ht.eventually (eventually_ge_atTop G), ht.eventually (eventually_ge_atTop (Fintype.card I:ℝ)),
    ht.eventually (eventually_ge_atTop (Real.log ((l:ℝ)+1))),
    ht.eventually (eventually_ge_atTop (Real.log (((Fintype.card I:ℝ)+1)*((b:ℝ)+1)^Fintype.card I))),
    ht.eventually (eventually_ge_atTop (((d₀+44:ℕ):ℝ)+1))]
    with j hlog hj hm hr hb hg hc hl ha hex
  intro R d J H₀ B₀ hB hB'
  have hR : 12 ≤ R := hr
  have hr1 : 1 ≤ R := by linarith
  have hr0 := zero_lt_one.trans_le hr1
  have hm1 : 1 ≤ (m j:ℝ) := by exact_mod_cast hm
  have hm0 := zero_lt_one.trans_le hm1
  let X := (m j:ℝ) * R^(d₀+44)
  let Z := (m j:ℝ) * R^(d₀+43)
  have hz1 : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hr1)
  have hzx : Z*R = X := by unfold Z X; rw [mul_assoc, ← pow_succ]
  have hzx' : Z ≤ X := hzx ▸ le_mul_of_one_le_right (zero_le_one.trans hz1) hr1
  have hxr : R ≤ X := hzx ▸ le_mul_of_one_le_left hr0.le hz1
  have hx1 := hr1.trans hxr
  have hlogx : Real.log X ≤ R^2 := by
    unfold X
    rw [Real.log_mul hm0.ne' (by positivity), Real.log_pow]
    have h : Real.log (m j:ℝ) ≤ R := hlog
    have he : ((d₀+44:ℕ):ℝ)+1 ≤ R := hex
    linarith only [h,mul_le_mul_of_nonneg_right he hr0.le,
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr0)
        (Nat.cast_nonneg (α:=ℝ) (d₀+44)), Nat.cast_nonneg (α:=ℝ) (d₀+44)]
  have hd : (m j:ℝ)*R^(d₀+3) ≤ Z :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by omega : d₀+3 ≤ d₀+43)) hm0.le
  have hd' : (d:ℝ) ≤ Z := (Nat.floor_le (by positivity)).trans hd
  have hj' : (J:ℝ) ≤ (m j:ℝ)*R^41 := by
    refine hj.2.trans ?_
    change 2 * (m j:ℝ) * R^40 ≤ (m j:ℝ)*R^41
    rw [show 2 * (m j:ℝ) * R^40 = (m j:ℝ)*R^40*2 by ring, pow_succ R 40, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith : 2 ≤ R) (by positivity)
  have hjz : (J:ℝ) ≤ Z := hj'.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by omega : 41 ≤ d₀+43)) hm0.le)
  have hjb : (J:ℝ)*b ≤ Z := by
    refine (mul_le_mul hj' (show (b:ℝ) ≤ R from hb) (by positivity) (by positivity)).trans ?_
    rw [mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by omega : 42 ≤ d₀+43)) hm0.le
  have hsum : ((d+J*b:ℕ):ℝ)+1 ≤ X := by
    push_cast
    rw [← hzx]
    linarith only [hd',hjb,hz1,mul_le_mul_of_nonneg_left hR (zero_le_one.trans hz1)]
  have hh : 0 ≤ H₀ := by unfold H₀; positivity
  have hh' : H₀ ≤ 2*X := mul_le_mul_of_nonneg_left (hd.trans hzx') (by norm_num)
  obtain ⟨hn,hw,hnl,hw'⟩ := wordBound I l J d b H₀ G X R hr1 hx1 hlogx
    (hjz.trans hzx') hsum hh hh' hG hg ((show (Fintype.card I:ℝ) ≤ R from hc).trans hxr) hl ha
  have hBX : B₀ * ((d+J*b:ℕ):ℝ) ≤ X * R^w := by
    rw [mul_comm]
    exact mul_le_mul (by linarith only [hsum]) hB' hB (zero_le_one.trans hx1)
  have hbig : 11*(X*R^2) + X*R^w ≤ (m j:ℝ)*R^(d₀+w+55) := by
    have hX := zero_le_one.trans hx1
    have hp (p : ℕ) (h : p ≤ w+10) : X*R^p ≤ X*R^(w+10) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 h) hX
    have he : X*R^(w+10)*R = (m j:ℝ)*R^(d₀+w+55) := by
      unfold X
      rw [mul_assoc, ← pow_succ, mul_assoc, ← pow_add, show d₀+44+(w+10+1) = d₀+w+55 by omega]
    rw [← he]
    linarith only [hp 2 (by omega),hp w (by omega),mul_le_mul_of_nonneg_left hR
      (show 0 ≤ X*R^(w+10) by positivity)]
  have hz : 10*(X*R^2) ≤ (m j:ℝ)*R^(d₀+w+55) := by
    linarith only [hbig,show 0 ≤ X*R^2 by positivity, show 0 ≤ X*R^w by positivity]
  refine ⟨add_nonneg (add_nonneg hn (mul_nonneg hB (Nat.cast_nonneg _))) hnl, ?_,
    hw.trans hz, (le_add_of_nonneg_right hh).trans (hw.trans hz)⟩
  change zeroWordHeight I l J d b H₀ G + B₀ * ((d+J*b:ℕ):ℝ) +
    Real.log ((((d+J*b:ℕ):ℝ)+1)^Fintype.card I) ≤ _
  linarith only [hw,hh,hBX,hw',hbig]

#print axioms towerHeightGrowth
end Q484.QuantTheta


