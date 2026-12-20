import Q484.JointCrystal.ManyPairRightDenAt
namespace Q484.CompareFull
open Q484.Stopping Q484.Scales Q484.Smooth Q484.Compression Q484.Upper Filter
open scoped Classical
set_option maxHeartbeats 1600000

theorem manyPairRightScaleSmall {seq Δ : ℕ → ℕ} (paper : PaperScale seq Δ)
    {r d : ℕ} (hr : 0 < r) (hdim : 0 < d) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R := smoothR m
    let N := m ^ (2*r)
    let β := Fin ⌈X m^3⌉₊
    let P₁ := ↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin (2*r) → β)
    ∀ [NeZero N] [Nonempty β],
    let G := Multiplicative (Fin d → ZMod N)
    ∀ c : ℝ, 44 ≤ c ∨ ((m*⌈R⌉₊^(2*r+65) : ℕ) : ℝ) ≤ (m:ℝ)*R^c →
    let M := (m:ℝ)*R^(c+1)
    ((Fintype.card (Fin (2*r) × β → G) * (jetOrder m + full.card * (m-1)).factorial : ℕ) : ℝ) ≤
      (2:ℝ)^M := by
  filter_upwards [manyPairRightDenAt paper (show 2 ≤ 2*r by omega) hdim,
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop 1)] with i cost hR
  intro m R N β P₁ full nz nb G c hc M
  have h : 1 ≤ R := hR
  apply cost (fun _ (g : G) => g.toAdd) (fun _ => ⟨fun _ _ e => congrArg Multiplicative.ofAdd e,
    fun y => ⟨Multiplicative.ofAdd y,rfl⟩⟩)
  rcases hc with hc|hc
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h (by norm_num; linarith)
  · refine le_trans ?_ (hc.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h (show c ≤ c+1 by linarith)) (Nat.cast_nonneg m)))
    rw [Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h (by omega : 45 ≤ 2*r+65)).trans
      (pow_le_pow_left₀ (zero_le_one.trans h) (Nat.le_ceil R) _)) (Nat.cast_nonneg m)

#print axioms manyPairRightScaleSmall
end Q484.CompareFull
