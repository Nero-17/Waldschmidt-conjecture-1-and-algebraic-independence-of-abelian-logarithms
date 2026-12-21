import Q484.Scales.Absorption
import Q484.SignedFull.DirectGridRawBudget

namespace Q484.HeightGrid.Direct
open Q484.Scales Q484.Signed.Direct Filter

theorem precision_gap {m D : ℕ → ℕ} (s : PaperScale m D)
    {a b : ℝ} (hab : a < b) (k : ℕ) (C e f : ℝ) :
    ∀ᶠ i in atTop, precision a (m i) (D i) *
      (C * (auxU k (m i):ℝ)^e * smoothR (m i)^f) ≤ precision b (m i) (D i) := by
  filter_upwards [s.absorb k C e f (show 0 < 2*b-2*a by linarith),
    s.D_top.eventually (eventually_gt_atTop 0)] with i h hd
  have hd' : 0 < (D i:ℝ) := by exact_mod_cast hd
  unfold precision
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (m i:ℝ)*(D i:ℝ)^(2*a))).trans ?_
  rw [mul_assoc, ← Real.rpow_add hd', show 2*a+(2*b-2*a) = 2*b by ring]

theorem chosen_split_scale {m D : ℕ → ℕ} (s : PaperScale m D)
    {α α₁ a : ℝ} (ha : 0 < α) (h₁ : α < α₁) (h₂ : α₁ < a)
    (k : ℕ) (C e f : ℝ) :
    ∀ᶠ i in atTop,
    let u := auxU k (m i)
    let receive := precision ((α₁+α)/2) (m i) (D i)
    let rawPrec := precision α₁ (m i) (D i)
    let factor := C * (u:ℝ)^e * smoothR (m i)^f
    receive * factor ≤ rawPrec ∧
    rawPrec * factor ≤ precision a (m i) (D i) ∧
    ∀ height bits : ℝ, height ≤ receive → bits ≤ (m i:ℝ)*smoothR (m i)^f →
      gridRawPrecision height bits (u^100) ≤ rawPrec := by
  have gap : (α₁+α)/2 < α₁ := by linarith
  filter_upwards [precision_gap s gap k C e f, precision_gap s h₂ k C e f,
    precision_gap s gap k 1 0 0,
    precision_gap s (show 0 < α₁ by linarith) k 1 100 f,
    precision_gap s (show 0 < α₁ by linarith) k 1 0 f] with i hr hg h₀ hu hb
  intro u receive rawPrec factor
  refine ⟨hr,hg,?_⟩
  intro height bits hh hbits
  simp only [Real.rpow_zero, one_mul, mul_one] at h₀
  simp only [precision, mul_zero, Real.rpow_zero, one_mul, mul_one] at hu hb
  have hp : 0 ≤ rawPrec := by unfold rawPrec precision; positivity
  have hmul : ((u^100:ℕ):ℝ)*bits ≤ rawPrec := by
    refine (mul_le_mul_of_nonneg_left hbits (Nat.cast_nonneg _)).trans ?_
    rw [Nat.cast_pow, mul_left_comm]
    rw [show (100:ℝ) = ((100:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hu
    exact hu
  have hbits' : bits ≤ rawPrec := hbits.trans hb
  have hh' : height ≤ rawPrec := hh.trans h₀
  unfold gridRawPrecision
  exact max_le hp (by rw [add_mul, one_mul]; linarith only [hmul,hbits',hh',hp])

#print axioms chosen_split_scale
end Q484.HeightGrid.Direct
