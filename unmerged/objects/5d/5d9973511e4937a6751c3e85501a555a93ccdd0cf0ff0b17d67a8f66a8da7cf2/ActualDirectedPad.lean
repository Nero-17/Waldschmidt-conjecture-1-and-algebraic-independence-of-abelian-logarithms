import Q484.MovingCompare.PadCard
import Q484.MovingCompare.PadScale
import Q484.MovingCompare.FullScale
import Q484.Tensor.CoordinateGain

namespace Q484.TraceNext
open Q484.MovingCompare Q484.Compression Q484.Scales Q484.Tensor Q484.Readout Filter

theorem actualDirectedPad {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (n : ℕ) {η a : ℝ} (hη : 0 < η) (ha : 0 ≤ a) :
    ∀ᶠ i in atTop,
    let f := ⌈(X (m i))^3⌉₊^k
    let N := m i ^ k
    let R := smoothR (m i)
    ∀ {ca ci : ℕ},
      (∃ (w c₀ b : ℕ) (v : Fin w → Fin n → ℤ),
        let q := sideMultiplier (fun j => ‖v j‖) (D i) (2*a*k) η
        0 < w ∧ w ≤ n ∧ 0 < b ∧ b ≤ m i ∧ c₀*N^w*b = N^n ∧
        (∀ j, v j ≠ 0) ∧
        (D i:ℝ)^(η+2*a*k*(w:ℝ)) * (∏ j, ‖v j‖) ≤ (b:ℝ) ∧
        ca = (c₀*N^w*(∏ j, q j))^f ∧ ci = (tileRows b (∏ j, q j))^f) →
      ∀ H : ℕ, H*ca*ci - H*N^(n*f) ≤ ⌊((H*N^(n*f):ℕ):ℝ) / R^30⌋₊ ∧
        H*ca*ci - H*N^(n*f) ≤ ⌊((H*N^(n*f):ℕ):ℝ) / R^3⌋₊ := by
  filter_upwards [eventual_pad_size scale hk n hη, full_scale scale k,
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i hs hf hd hr
  intro f N R ca ci h H
  obtain ⟨w,c₀,b,v,hw,hw',hb,_,he,hv,hbudget,hca,hci⟩ := h
  have hq := (coordinate_side_budget v hw hv (by exact_mod_cast hd : (1:ℝ) ≤ D i)
    (by positivity : 0 ≤ 2*a*k) hη.le hb hbudget).2
  have ht := pad_budget hb hf.1 (smoothR_pos _) hq (hs w f hw' hf.1 hf.2.1)
  have he' : c₀*(b*N^w) = N^n := by rw [mul_comm b, ← mul_assoc]; exact he
  have hR : 1 ≤ R := hr
  have hpad : ((H*ca*ci - H*N^(n*f) : ℕ):ℝ)*R^30 ≤ ((H*N^(n*f):ℕ):ℝ) := by
    rw [mul_assoc, mul_comm H (ca*ci), hca, hci]
    exact pad_card (H := H) hR hb he' ht
  have hpos : 0 < R := smoothR_pos _
  exact ⟨Nat.le_floor ((le_div_iff₀ (by positivity)).mpr hpad),
    Nat.le_floor ((le_div_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by decide : 3 ≤ 30))
        (Nat.cast_nonneg _)).trans hpad))⟩

theorem actualDirectedFee {A I H X : Type} [Fintype A] [Fintype I] [Fintype H] [Fintype X]
    {len b fee dim h r s : ℕ} (hh : Fintype.card H = h) (hx : Fintype.card X = dim)
    (hpad : h*Fintype.card A*Fintype.card I - dim ≤ b)
    (hfee : len*(b+r+s) ≤ fee) (hlen : 1 ≤ len) :
    Fintype.card ((H × A) × I) - Fintype.card X ≤ fee := by
  rw [Fintype.card_prod, Fintype.card_prod, hh, hx]
  exact hpad.trans ((show b ≤ b+r+s by omega).trans ((Nat.le_mul_of_pos_left _ hlen).trans hfee))

end Q484.TraceNext
