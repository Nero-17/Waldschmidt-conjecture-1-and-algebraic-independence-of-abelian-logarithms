import Q484.JointCrystal.PairOrbitDualN7

namespace Q484.JointCrystal
open Matrix

theorem pairOrbitBijectiveN7 {d N : ℕ} {ι G : Type}
    (κ : (ZMod N)ˣ) (label : G ≃ (Fin d → ZMod N))
    (R : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (phase : ι → G → Fin d → ZMod N)
    (hphase : ∀ r b, phase r b =
      (κ.val • (↑(R⁻¹) : Matrix (Fin d) (Fin d) (ZMod N))ᵀ) *ᵥ label b) :
    ∀ r, Function.Bijective (phase r) := by
  intro r
  let back := fun v : Fin d → ZMod N =>
    label.symm ((↑R : Matrix (Fin d) (Fin d) (ZMod N))ᵀ *ᵥ ((κ⁻¹).val • v))
  have hl : Function.LeftInverse back (phase r) := by
    intro b
    unfold back
    rw [hphase, Matrix.smul_mulVec, smul_smul, Units.inv_mul, one_smul,
      Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.inv_mul,
      Matrix.transpose_one, Matrix.one_mulVec, label.symm_apply_apply]
  have hr : Function.RightInverse back (phase r) := by
    intro v
    unfold back
    rw [hphase, label.apply_symm_apply, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one, Matrix.one_mulVec,
      smul_smul, Units.mul_inv, one_smul]
  exact ⟨hl.injective, hr.surjective⟩

#print axioms pairOrbitBijectiveN7
end Q484.JointCrystal
