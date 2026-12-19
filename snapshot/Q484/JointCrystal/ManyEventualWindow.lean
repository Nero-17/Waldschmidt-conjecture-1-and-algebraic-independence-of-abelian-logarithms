import Q484.JointCrystal.ManyAtWindow
import Q484.JointCrystal.ManyPrecision
import Q484.JointCrystal.ManyArithmeticGrowth

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Q484.Criterion Q484.Readout MvPolynomial Filter
variable {σ K : Type} [Fintype σ] [DecidableEq σ] [Field K] [CharZero K]
set_option maxHeartbeats 1200000 in
theorem manyEventualWindow {h : ℕ} (p : MvPolynomial (Empty ⊕ Slots σ) ℚ)
    (F : Frame ℂ) (hf : F.det ≠ 0) (B : σ → Frame K) (hb : ∀ s, (B s).det = 1)
    (a : σ → Fin 5 → ℕ) (ha : manyAnchorValue p a ≠ 0)
    (Φ : (Words σ h → ℂ) →L[ℂ] ℂ)
    (read : ∀ {D : ℕ} (i : ManyNode σ D), Φ (manyGridVector h F i) = F.det ^ h * manyGridValue p i)
    (b : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ (y : ManyNode σ (m^b)), manyNodeNat y = a →
    ∀ W : Submodule ℂ (Words σ h → ℂ),
    (∀ i : ManyNode σ (m^b), ∃ z ∈ W, ‖manyGridVector h F i - z‖ ≤ ((2:ℝ)^(2*m^4))⁻¹) →
    Arithmetic W Φ (manyPhysicalJet h F (manyGridValue p) y) m
      (manyReceivingJet h B y (aeval (manyEntries Empty.elim B) p)
        (manyGridValueOver K p y) = pureCoordinates (2*h) (manyDirection σ K)) →
    aeval (manyEntries Empty.elim B) p ≠ 0 := by
  let v := pairColumn h F (fun s => F * fiveShears (fun t => (a s t : ℂ)))
  have ht : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4, manyPrecision_upper ht ‖Φ‖, manyPrecision_upper ht ‖v‖,
    manyPrecision_lower ht (norm_pos_iff.mpr ha),
    manyPrecision_lower ht (norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero h hf) ha)),
    manyGridValue_eventually p b] with m hm op vec anchor lower values
  intro y hy W approx input
  have hv : manyGridVector h F y = v := by
    unfold manyGridVector manyNodeMatrix
    rw [hy]
  have hval : manyGridValue p y = manyAnchorValue p a := by rw [manyGridValue_anchor,hy]
  refine manyAtWindow p F B hb y W Φ read m m (manyPrecision m) (Nat.cast_nonneg _) ?_
    op (hv ▸ vec) values ?_ ?_ ?_ input
  · simpa only [Nat.cast_pow] using manyPrecision_le hm
  · rw [hval]; exact lower
  · rw [hval]; exact anchor
  · rw [← manyPrecision_inv]; exact approx

end Q484.JointCrystal

