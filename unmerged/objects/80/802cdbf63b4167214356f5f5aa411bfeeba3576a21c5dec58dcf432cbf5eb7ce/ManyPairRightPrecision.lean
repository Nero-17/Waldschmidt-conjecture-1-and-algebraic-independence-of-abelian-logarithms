import Q484.JointCrystal.ManyPairRightDenAt
namespace Q484.CompareFull
open Q484.Stopping Q484.Scales Q484.Smooth Q484.Compression Q484.Upper Filter
open scoped Classical
set_option maxHeartbeats 1600000

theorem manyPairRightPrecision {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop,
    let m := seq i
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    ∀ [NeZero N] [Nonempty β],
    let G := Multiplicative (Fin d → ZMod N)
    ((Fintype.card (Fin k × β → G) * (jetOrder m + full.card * (m-1)).factorial : ℕ) : ℝ) ≤
      (2:ℝ)^(precision a m (deg i)) := by
  filter_upwards [manyPairRightDenAt scale hk hdim,
    (scale.R_D 45 (show 0 < 2*a by positivity)).def zero_lt_one] with i cost small
  intro m N β P₁ full nz nb G
  have hR : smoothR m ^ (45:ℕ) ≤ (deg i:ℝ)^(2*a) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (smoothR_pos (seq i)).le (45:ℝ)),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (deg i)) (2*a)),one_mul,Real.rpow_ofNat] using small
  exact cost (fun _ (g : G) => g.toAdd) (fun _ => ⟨fun _ _ h => congrArg Multiplicative.ofAdd h,
    fun y => ⟨Multiplicative.ofAdd y,rfl⟩⟩) _ (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg m))

#print axioms manyPairRightPrecision
end Q484.CompareFull
