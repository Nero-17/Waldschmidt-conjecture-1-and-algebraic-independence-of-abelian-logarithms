import Q484.FourierCut.NodeNumerics
import Q484.Smooth.FourierRowBound
import Q484.Scales.Absorption
namespace Q484.FourierCut
open Q484.Scales Q484.Smooth Filter
set_option maxHeartbeats 1800000


theorem movingBoxNumerics {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a)
    (E : ℕ) (d d₀ : ℕ) (hd : k+75 ≤ d₀)
    {T : ℝ} (hT : 0 ≤ T) (s C : ℝ) (hC : s+20 ≤ C) {z : ℝ} (hz : ((d₀+10:ℕ):ℝ) ≤ 10*z) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let P := precision a (m i) (D i)
      let P₀ := precision 0 (m i) (D i)
      let H := ⌈P₀ * R^((d₀+6:ℕ):ℝ)⌉₊
      let q := ⌈P * R^(((d₀+6:ℕ):ℝ)+1+T+(k:ℝ)+70)⌉₊
      let L := ⌈P * R^s⌉₊
      let side := ⌊(m i:ℝ)*(D i:ℝ)^(2*a)*R^C⌋₊
      let J₀ := m i * ⌈R⌉₊^(k+65)
      let β := Fin ⌈X (m i)^3⌉₊
      let t := Fintype.card (Fin k × β)
      let mass := (2*(m i:ℝ)^2+1)^d*(2:ℝ)^H
      let Wmax := (2:ℝ)^(P*R^((d₀+10:ℕ):ℝ))
      ∀ (v : Fin d → Fin d → ℂ), (∀ j r, ‖v j r‖ ≤ (m i:ℝ)^E) →
      Wmax ≤ 2^(P*R^(10*z)) ∧
      (2 ≤ R ∧ 4*⌈R⌉₊^3*t ≤ ⌈R⌉₊^8 ∧ 0 < side ∧ side ≤ m i^k ∧
      (∀ {k₃ : ℕ}, (Fin k₃ ≃ Fin k × β × Fin d) →
        4*⌈R⌉₊^3*(4*k₃*L) ≤ side) ∧
      0 ≤ Wmax ∧ (L ≤ m i^2 → mass^t ≤ Wmax ∧
        (t:ℝ)*(1/2:ℝ)^q*(mass*(1+fourierRowBound v*L)^J₀+(1/2:ℝ)^q)^(t-1) ≤ (2:ℝ)^(-3*P*R^T))) ∧ L ≤ m i^2 := by
  have ht : Tendsto (fun i => (m i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp scale.m_top
  filter_upwards [node_numerics_precise scale hk ha (E+1) d d₀ hd hT s C hC,
    scale.precision_square a s, scale.D_top.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (1 + (d:ℝ)*d*(2*Real.pi)))] with i num hs hD hm
  intro R P P₀ H q L side J₀ β t mass Wmax v hv
  obtain ⟨hx,ht₀,hs₁,hs₂,hw,hw₀,hsmall⟩ := num
  have hL : L ≤ m i^2 := Nat.ceil_le.mpr (by rw [Nat.cast_pow]; exact hs)
  have hR : 1 ≤ R := (by norm_num : (1:ℝ) ≤ 2).trans hx
  have hW : Wmax ≤ 2^(P*R^(10*z)) := by
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR hz) (by unfold P precision; positivity))
  refine ⟨hW,⟨hx,ht₀,hs₁,hs₂,hw,hw₀,?_⟩,hL⟩
  intro hl
  obtain ⟨hmass₁,hbig⟩ := hsmall hl
  have hP : P₀ ≤ P := by
    unfold P₀ P precision
    simp only [mul_zero,Real.rpow_zero,mul_one]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow (by exact_mod_cast hD) (by positivity))
  have hx' : 0 ≤ R := zero_le_one.trans hR
  have hH : H ≤ ⌈P * R^((d₀+6:ℕ):ℝ)⌉₊ :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right hP (by positivity))
  have hmass : mass ≤ (2*(m i:ℝ)^2+1)^d*(2:ℝ)^⌈P * R^((d₀+6:ℕ):ℝ)⌉₊ :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hH) (by positivity)
  have hm₀ : 0 ≤ mass := by unfold mass; positivity
  have hK : fourierRowBound v ≤ (m i:ℝ)^(E+1) := by
    change 1 + (d:ℝ)*d*(2*Real.pi) ≤ (m i:ℝ) at hm
    have hm₁ : 1 ≤ (m i:ℝ) := (le_add_of_nonneg_right (by positivity)).trans hm
    calc
      _ ≤ 1 + ∑ _j : Fin d, (∑ _r : Fin d, (m i:ℝ)^E) * (2*Real.pi) :=
        add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun r _ => hv j r) (by positivity))
      _ ≤ (m i:ℝ)^E * (1 + (d:ℝ)*d*(2*Real.pi)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith only [one_le_pow₀ hm₁ (n:=E)]
      _ ≤ _ := by rw [pow_succ]; exact mul_le_mul_of_nonneg_left hm (by positivity)
  have hK₀ := (fourierRowBound_spec v).1.le
  refine ⟨(pow_le_pow_left₀ hm₀ hmass t).trans hmass₁,?_⟩
  apply le_trans _ hbig
  gcongr

#print axioms movingBoxNumerics
end Q484.FourierCut
