import Q484.SignedFull.DirectGridRawBudget
import Q484.SignedFull.EtaActualScale
import Q484.SignedFull.DirectRegActualGrid

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Scales Filter
set_option maxHeartbeats 1500000

theorem networkBudget {P₀ ρ n loss height bits : ℝ} {t : ℕ}
    (hp : 1 ≤ P₀) (hr : 8 ≤ ρ) (hn : 0 ≤ n)
    (ht : (t:ℝ) ≤ ρ) (hh : height ≤ P₀ * ρ^(n+6))
    (hb : bits ≤ P₀ * ρ^(n+5)) :
    let gain := P₀ * ρ^n
    let precision := P₀ * ρ^(n+6)
    let bound := (2:ℝ)^(P₀ * ρ^loss)
    2 * (gain * ρ^(5:ℝ)) + 1 ≤ precision ∧
    gridRawPrecision height bits t ≤ precision ∧
    0 ≤ bound ∧ bound ≤ (2:ℝ)^(P₀ * ρ^loss) ∧
    (2:ℝ)^(-precision) ≤ (2:ℝ)^(-2 * (gain * ρ^(5:ℝ))) / 2 := by
  intro gain precision bound
  have hr₁ : 1 ≤ ρ := by linarith
  have hr₀ : 0 < ρ := by linarith
  have hg : 1 ≤ gain := one_le_mul_of_one_le_of_one_le hp (Real.one_le_rpow hr₁ hn)
  have h₅ : 1 ≤ gain * ρ^(5:ℝ) :=
    one_le_mul_of_one_le_of_one_le hg (Real.one_le_rpow hr₁ (by norm_num))
  have h₆ : precision = gain * ρ^(5:ℝ) * ρ := by
    unfold precision gain
    rw [show n + 6 = n + 5 + 1 by ring, Real.rpow_add_one hr₀.ne', Real.rpow_add hr₀]
    ring
  have hgap : 2 * (gain * ρ^(5:ℝ)) + 1 ≤ precision := by
    rw [h₆]
    nlinarith only [h₅,hr]
  have hb' : bits ≤ gain * ρ^(5:ℝ) := by
    unfold gain
    rwa [mul_assoc, ← Real.rpow_add hr₀]
  refine ⟨hgap,max_le (by linarith only [hgap,h₅]) ?_,by unfold bound; positivity,le_rfl,?_⟩
  · have ht' : (t:ℝ)+1 ≤ 2*ρ := by linarith
    have h := (mul_le_mul_of_nonneg_left hb' (by positivity : (0:ℝ) ≤ (t:ℝ)+1)).trans (mul_le_mul_of_nonneg_right ht' (zero_le_one.trans h₅))
    linarith only [h,h₆,hh,hgap,h₅]
  · rw [← Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem networkActualBudget {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {e n : ℝ} (he : 0 ≤ e) (hn : 0 ≤ n) (loss : ℝ) :
    ∀ᶠ i in atTop,
    let ρ := smoothR (m i)
    let P₀ := (m i:ℝ)*(D i:ℝ)^e
    let t := (auxU k (m i))^100
    let gain := P₀ * ρ^n
    let precision := P₀ * ρ^(n+6)
    let bound := (2:ℝ)^(P₀*ρ^loss)
    ∀ height bits : ℝ, height ≤ precision → bits ≤ P₀ * ρ^(n+5) →
    2 * (gain * ρ^(5:ℝ)) + 1 ≤ precision ∧
    gridRawPrecision height bits t ≤ precision ∧
    0 ≤ bound ∧ bound ≤ (2:ℝ)^(P₀ * ρ^loss) ∧
    (2:ℝ)^(-precision) ≤ (2:ℝ)^(-2 * (gain * ρ^(5:ℝ))) / 2 := by
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 1),h.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 8),
    (h.U_R k ((100:ℕ):ℝ) zero_lt_one).def zero_lt_one] with i hm hd hr ht
  intro ρ P₀ t gain precision bound height bits hh hb
  have hP : 1 ≤ P₀ := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hm)
    (Real.one_le_rpow (Nat.one_le_cast.mpr hd) he)
  rw [Real.rpow_natCast, Real.rpow_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_pos (smoothR_pos _)] at ht
  exact networkBudget (loss:=loss) (t:=t) hP hr hn (by simpa only [t,Nat.cast_pow] using ht) hh hb

#print axioms networkActualBudget
end Q484.Signed.Direct
