import Q484.CrystalFull.ManyCurves

namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal MvPolynomial
variable {σ : Type} [DecidableEq σ] [Fintype σ]

theorem many_readout_comparison (q : MvPolynomial (Empty ⊕ Slots σ) ℚ) :
    ∃ n : ℕ, ∀ h ≥ n, ∃ R : Form σ h,
      (∀ (F : Frame ℂ) (U : σ → Frame ℂ), F.det ≠ 0 →
        (R (pairColumn h F U) = 0 ↔
          aeval (manyEntries Empty.elim (fun i => F⁻¹ * U i)) q = 0)) ∧
      (∀ (F : Frame ℂ) (B : σ → Frame ℂ), F.det ≠ 0 →
        R (pairColumn h F (fun i => F * B i)) =
          F.det ^ h * aeval (manyEntries Empty.elim B) q) := by
  obtain ⟨n, hn⟩ := many_readout q
  refine ⟨n, ?_⟩
  intro h hh
  obtain ⟨R, hR⟩ := hn h hh
  refine ⟨R, ?_, ?_⟩
  · intro F U hF
    rw [hR F U hF, mul_eq_zero, or_iff_right (pow_ne_zero h hF)]
  · intro F B hF
    have hi : (fun i => F⁻¹ * (F * B i)) = B := by
      funext i
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul F (isUnit_iff_ne_zero.mpr hF),
        Matrix.one_mul]
    rw [hR F (fun i => F * B i) hF, hi]

end Q484.CrystalFull
