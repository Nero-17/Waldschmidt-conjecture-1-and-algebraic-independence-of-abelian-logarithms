import Q484.CompareFull.PrincipalNorm
import Q484.MovingCompare.Spaces
import Q484.Smooth.GlobalBoxesCard
import Q484.Scales.Absorption
import Q484.MovingCompare.Spaces
import Q484.Local.BallPlaces
import Q484.CompareFull.ReceiveLogCard
import Q484.CompareFull.ReceiveThreshold
import Q484.CompareFull.ReceiveLift
namespace Q484.QuantTheta
open Q484.CompareFull
open Q484.Stopping Q484.Scales Q484.Smooth Q484.MovingCompare Filter
open scoped Classical
set_option maxHeartbeats 2200000

theorem receiveLogCard {θ : ℝ} (ht₀ : 0 < θ) {M D : ℕ → ℕ} (scale : PaperScale M D)
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) :
    ∀ᶠ i in atTop,
    let m := M i
    let β := Fin ⌈X m^3⌉₊
    let N := m^k
    let P := (m:ℝ)*(D i:ℝ)^((1+θ)*exponent d k)
    ∀ [NeZero N] {G : Type} [Fintype G]
      (q : Fin k × β → G → Fin d → ZMod N), (∀ r, Function.Bijective (q r)) →
      Real.log (Fintype.card (JetIndex d (jetOrder m) × G) : ℝ) ≤ P := by
  have hlim := (((scale.R_D ((2:ℕ):ℝ) one_pos).trans (scale.D_m 1 one_pos)).const_mul_left
    (2*(d:ℝ))).bound one_pos
  filter_upwards [principalNorm scale (show 0 < k by omega) d 0, hlim,
    scale.m_top.eventually (eventually_gt_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1)] with i norm hsmall hm hD
  intro m β N P nz G fg q hq
  have hm₁ : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m from hm)
  have hD₁ : 1 ≤ (D i:ℝ) := by exact_mod_cast hD
  have hx : 0 < X m := div_pos (Real.log_pos hm₁) (Real.log_pos (by norm_num))
  let r : Fin k × β := (⟨0,by omega⟩, ⟨0,Nat.ceil_pos.mpr (by positivity)⟩)
  have hg : Fintype.card G = N^d := by
    simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using
      Fintype.card_congr (Equiv.ofBijective (q r) (hq r))
  have hp : (m:ℝ) ≤ P := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow hD₁ (by unfold exponent; positivity : 0 ≤ (1+θ)*exponent d k))
  have hcost : 2*(d:ℝ)*smoothR m^2 ≤ (m:ℝ) := by
    simpa only [Real.rpow_natCast,Real.rpow_one,Real.norm_eq_abs,one_mul,
      abs_of_nonneg (show 0 ≤ 2*(d:ℝ)*smoothR (M i)^2 by positivity),
      Nat.abs_cast] using hsmall
  obtain ⟨_,_,_,hbase,_⟩ := norm (B := 1) (b := 0) le_rfl
    (by simp) le_rfl (by simp)
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast hdim
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from NeZero.pos N)
  have hsum : (N:ℝ)+(N:ℝ)*jetOrder m ≤ Real.exp (smoothR m^2) := by
    rw [one_mul] at hbase
    exact (le_mul_of_one_le_left (by positivity) hd).trans
      ((le_add_of_nonneg_left zero_le_one).trans hbase)
  have hJ : (jetOrder m:ℝ) ≤ Real.exp (smoothR m^2) :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hN).trans
      ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hsum)
  have hN' : (N:ℝ) ≤ Real.exp (smoothR m^2) :=
    (le_add_of_nonneg_right (by positivity)).trans hsum
  have hc : (Fintype.card (JetIndex d (jetOrder m) × G):ℝ) ≤ Real.exp P := by
    rw [Fintype.card_prod,hg]
    refine (Nat.cast_le.mpr (Nat.mul_le_mul_right (N^d) (jetIndex_card_le_pow d (jetOrder m)))).trans ?_
    have hb := target_passive_card (n := 1) (d := d) (sq_nonneg _) hJ hN'
    rw [pow_one,Nat.cast_one,mul_one] at hb
    exact hb.trans (Real.exp_le_exp.mpr (hcost.trans hp))
  by_cases hz : Fintype.card (JetIndex d (jetOrder m) × G) = 0
  · rw [hz,Nat.cast_zero,Real.log_zero]
    exact (Nat.cast_nonneg _).trans hp
  exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))).mpr hc

#print axioms receiveLogCard
end Q484.QuantTheta



namespace Q484.QuantTheta
open Q484.CompareFull
open Q484.Scales Q484.MovingCompare Q484.Local Filter

/-- The same index cutoff works for all receiving fields with the stated
degree and root discriminant bound. -/
theorem receiveThreshold {θ : ℝ} (ht₀ : 0 < θ) {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (e₁ : ℕ) :
    ∀ᶠ i in atTop, ∀ (K : Type) [Field K] [NumberField K],
      (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (seq i:ℝ)^e₁ →
      ballThreshold K ≤ (seq i:ℝ)*(deg i:ℝ)^((1+θ)*exponent d k) := by
  have hk' : 0 < k := by omega
  have ha : 0 < (1+θ)*exponent d k := by unfold exponent; positivity
  filter_upwards [scale.threshold ha (2*(e₁:ℝ)),
    scale.m_top.eventually (eventually_gt_atTop 0)] with i he hm
  intro K _ _ hfield
  have hm' : 0 < (seq i:ℝ) := Nat.cast_pos.mpr hm
  have h₁ := (le_add_of_nonneg_right (Q484.Division.rootDiscr_nonneg K)).trans hfield
  have h₂ := (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) (Module.finrank ℚ K))).trans hfield
  have hprod := mul_le_mul h₁ h₂ (Q484.Division.rootDiscr_nonneg K) (by positivity)
  have hpos : 0 < (Module.finrank ℚ K:ℝ) * Q484.Division.rootDiscr K := by
    have hdeg : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
    have hdisc : 0 < |(NumberField.discr K:ℝ)| :=
      abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
    exact mul_pos hdeg (Real.rpow_pos_of_pos hdisc _)
  unfold ballThreshold
  refine (Real.log_le_log hpos hprod).trans ?_
  rw [Real.log_mul (pow_pos hm' _).ne' (pow_pos hm' _).ne', Real.log_pow]
  calc
    _ = (2*(e₁:ℝ))*Real.log (seq i:ℝ) := by ring
    _ ≤ (2*(e₁:ℝ))*(seq i:ℝ) := mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_sub_one_of_pos hm']) (by positivity)
    _ ≤ _ := by rw [mul_comm (2*(e₁:ℝ))]; exact mul_le_mul_of_nonneg_left he hm'.le

end Q484.QuantTheta


namespace Q484.QuantTheta
open Q484.CompareFull
open Q484.Stopping Q484.Scales Q484.Smooth Q484.MovingCompare Q484.Local Filter
open scoped Classical
set_option maxHeartbeats 1800000
theorem receiveLiftScale {θ : ℝ} (ht₀ : 0 < θ) {M D : ℕ → ℕ} (scale : PaperScale M D)
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (e₁ p : ℕ) {b₀ : ℝ} (hb₀ : 43 ≤ b₀) :
    ∀ᶠ i in atTop,
    let m := M i
    let β := Fin ⌈X m^3⌉₊
    let N := m^k
    let R := smoothR m
    let P := (m:ℝ)*(D i:ℝ)^((1+θ)*exponent d k)
    let L := P*R^(b₀-1)
    ∀ [NeZero N] {G : Type} [Fintype G]
      (q : Fin k × β → G → Fin d → ZMod N), (∀ r, Function.Bijective (q r)) →
    ∀ (K : Type) [Field K] [NumberField K],
      (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (M i:ℝ)^e₁ →
      1 ≤ L ∧ ballThreshold K ≤ L ∧ Real.log (Fintype.card (JetIndex d (jetOrder m) × G) : ℝ) ≤ L ∧
      P ≤ L ∧ (100 + 8*Real.log p)*L ≤ P*R^b₀*Real.log 2 := by
  filter_upwards [Q484.QuantTheta.receiveLogCard ht₀ scale hk hdim, Q484.QuantTheta.receiveThreshold ht₀ scale hk hdim e₁,
    scale.m_top.eventually (eventually_ge_atTop 1), scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually
      (eventually_ge_atTop (max 1 ((100 + 8*Real.log p)/Real.log 2)))] with i hi ht hm hd hr
  intro m β N R P L nz G fg q hq K _ _ hfield
  have hR : 1 ≤ R := (le_max_left _ _).trans hr
  have hR0 := zero_lt_one.trans_le hR
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm : (1:ℝ) ≤ m)
    (Real.one_le_rpow (by exact_mod_cast hd) (by unfold exponent; positivity))
  have hL : P ≤ L := le_mul_of_one_le_right (zero_le_one.trans hP)
    (Real.one_le_rpow hR (by linarith))
  refine ⟨hP.trans hL, (ht K hfield).trans hL, (hi q hq).trans hL, hL, ?_⟩
  have h : 100 + 8*Real.log p ≤ R*Real.log 2 :=
    (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp ((le_max_right _ _).trans hr)
  have hstep : L*R = P*R^b₀ := by
    unfold L
    rw [mul_assoc, ← Real.rpow_add_one hR0.ne', sub_add_cancel]
  rw [← hstep, mul_assoc, mul_comm L]
  exact mul_le_mul_of_nonneg_right h (zero_le_one.trans (hP.trans hL))
#print axioms receiveLiftScale
end Q484.QuantTheta


