import Q484.SignedFull.StationResidualUpperQ
import Q484.SignedFull.DirectFrameScale
import Q484.SignedFull.DirectNetworkBudget

namespace Q484.Signed.Direct
open Q484.Scales Q484.HeightGrid Filter Real
set_option maxHeartbeats 3000000

theorem chosen_station_scale {seq Δ : ℕ → ℕ} (h : PaperScale seq Δ)
    {k : ℕ} (hk : 0 < k) {α e b : ℝ} (ha : 0 < α) (he : α/2 ≤ e)
    (hb : 0 ≤ b) (rank : ℝ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let ρ := smoothR m
    let u := (auxU k m : ℝ)
    let t := (auxU k m)^100
    let q := upperQ α m (Δ i)
    let P := (m:ℝ)*(Δ i:ℝ)^e
    let gain := P*ρ^(b+4)
    let charge := 3*(q:ℝ)
    let precision := P*ρ^(b+4+6)
    0 < (m:ℝ) ∧ 0 < q ∧ (m:ℝ)*(4*u^102) ≤ q ∧ (q:ℝ) ≤ charge/3 ∧
    1 ≤ P ∧ 8 ≤ ρ ∧ (t:ℝ) ≤ ρ ∧
    0 < gain ∧ ρ^(-(1:ℝ))*rank < 2 ∧ charge ≤ gain*ρ^((1:ℝ)-1) ∧
    3*(gain*ρ^(5:ℝ))+1 ≤ (m:ℝ)^4 ∧ 2*(gain*ρ^(5:ℝ))+1 ≤ precision ∧
    gain*ρ^((1:ℝ)+1+2) ≤ (m:ℝ)^12 ∧
    -(gain*ρ^(1:ℝ))+gain*ρ^((1:ℝ)-1)+u+1 ≤ -(u^400) ∧
    -(gain*ρ^(5:ℝ))+gain*ρ^((1:ℝ)+1+2)+2*gain*ρ^((1:ℝ)-1)+u+1 ≤ -(u^400) := by
  have he₀ : 0 ≤ e := by linarith
  filter_upwards [stationResidualUpperQ h hk ha,
    etaActualScale h hk rank he₀ (show 0 ≤ b+4 by linarith),
    h.m_top.eventually (eventually_ge_atTop 1),h.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 8),
    (h.U_R k ((100:ℕ):ℝ) zero_lt_one).def zero_lt_one] with i hq hscale hm hd hr ht
  intro m ρ u t q P gain charge precision
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hm)
    (Real.one_le_rpow (Nat.one_le_cast.mpr hd) he₀)
  rw [Real.rpow_natCast, Real.rpow_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_pos (smoothR_pos _)] at ht
  obtain ⟨hm₀,hq₀,hQ,_⟩ := hq
  obtain ⟨hg,_,hbase,_,hkP,hp,hmax,hfirst,hsecond⟩ := hscale
  refine ⟨hm₀,hq₀,hQ,by unfold charge; linarith,hP,hr,by simpa only [t,Nat.cast_pow] using ht,
    hg,hbase,?_,hkP,hp,hmax,hfirst,hsecond⟩
  have hu : (q:ℝ) ≤ P+1 := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)*(Δ i:ℝ)^(α/2))).le.trans ?_
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hd) he) (Nat.cast_nonneg _)) _
  have hr₁ : 8 ≤ ρ := hr
  have hr₄ : 8 ≤ ρ^(b+4) := hr₁.trans (Real.self_le_rpow_of_one_le (by linarith) (by linarith))
  rw [sub_self,Real.rpow_zero,mul_one]
  unfold charge gain
  nlinarith only [hP,hu,mul_le_mul_of_nonneg_left hr₄ (show 0 ≤ P by linarith)]

#print axioms chosen_station_scale
end Q484.Signed.Direct
