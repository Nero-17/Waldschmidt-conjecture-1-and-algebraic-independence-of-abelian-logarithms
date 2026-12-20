import Q484.FourierCut.NodeNumerics
import Q484.Upper.BoxNumerics
namespace Q484.Upper
open Q484.Scales Q484.MovingCompare Filter
set_option maxHeartbeats 1800000

open Q484.FourierCut
theorem boxSharpNumerics {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a)
    {K : ℝ} (hK : 0 ≤ K) (d d₀ : ℕ) (hd : k+75 ≤ d₀)
    {T : ℝ} (hT : 0 ≤ T) (s C : ℝ) (hC : s+20 ≤ C) :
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
      let Wmax := (2:ℝ)^((m i:ℝ)*R^((d₀+10:ℕ):ℝ))
      2 ≤ R ∧ 4*⌈R⌉₊^3*t ≤ ⌈R⌉₊^8 ∧ 0 < side ∧ side ≤ m i^k ∧
      (∀ {k₃ : ℕ}, (Fin k₃ ≃ Fin k × β × Fin d) →
        4*⌈R⌉₊^3*(4*k₃*L) ≤ side) ∧
      0 ≤ Wmax ∧ (L ≤ m i^2 → mass^t ≤ Wmax ∧
        (t:ℝ)*(1/2:ℝ)^q*(mass*(1+K*L)^J₀+(1/2:ℝ)^q)^(t-1) ≤ (2:ℝ)^(-3*P*R^T)) := by
  filter_upwards [boxNumerics scale hk ha hK d d₀ hd hT s C hC,
    node_numerics_precise scale hk ha 1 d d₀ hd hT s C hC,
    scale.D_top.eventually (eventually_ge_atTop 1),
    scale.m_top.eventually (eventually_ge_atTop ⌈K⌉₊)] with i budget precise hD hm
  intro x P P₀ H q L side J₀ β t mass Wmax
  obtain ⟨hx,ht,hs₁,hs₂,hw,hw₀,hsmall⟩ := budget
  refine ⟨hx,ht,hs₁,hs₂,hw,hw₀,fun hL' => ⟨(hsmall hL').1,?_⟩⟩
  have hbig := (precise.2.2.2.2.2.2 hL').2
  have hKle : K ≤ (m i:ℝ)^1 := by
    rw [pow_one]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  have hP : P₀ ≤ P := by
    unfold P₀ P precision
    simp only [mul_zero,Real.rpow_zero,mul_one]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow (by exact_mod_cast hD) (by positivity))
  have hx' : 0 ≤ x := le_trans (by norm_num) hx
  have hH : H ≤ ⌈P * x^((d₀+6:ℕ):ℝ)⌉₊ :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right hP (by positivity))

  have hmass : mass ≤ (2*(m i:ℝ)^2+1)^d*(2:ℝ)^⌈P * x^((d₀+6:ℕ):ℝ)⌉₊ :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hH) (by positivity)
  have hm₀ : 0 ≤ mass := by unfold mass; positivity
  apply le_trans _ hbig
  gcongr

#print axioms boxSharpNumerics
end Q484.Upper

