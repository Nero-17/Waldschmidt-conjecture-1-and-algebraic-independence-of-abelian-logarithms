import Q484.JointCrystal.ManyArithmeticScalar

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Q484.Criterion Q484.Readout Matrix

theorem chosenSignedSingle {S E : Type} [Fintype S] [DecidableEq S] [NormedField E]
    {N : ℕ} (k : ℕ) (Bₚ : S → Frame E) (a₀ : ManyNode S N) (fp fa A D T : E)
    {ε : ℝ} (hb : ∀ s, (Bₚ s).det = 1) (hT : T = (1 - fp / fa) * D)
    (hclose : ‖A - D‖ ≤ ε) :
    ∃ a b : (Fin (2*k) → Letter S) → E,
      A = ∑ w, a w * pureCoordinates (2*k) (manyDirection S E) w ∧
      T = ∑ w, b w * manyReceivingJet k Bₚ a₀ fp fa w ∧
      ∀ w, ‖a w - b w‖ ≤ ε := by
  classical
  let z : Fin (2*k) → Letter S := fun _ => (none,0,0)
  refine ⟨fun w => if w = z then A else 0, fun w => if w = z then D else 0, ?_, ?_, ?_⟩
  · simp [ite_mul, z, pureCoordinates, manyDirection]
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [show manyReceivingJet k Bₚ a₀ fp fa z = 1 - fp / fa from
      many_scalar_receiving k Bₚ a₀ fp fa hb, mul_comm D]
    exact hT
  · intro w
    by_cases hw : w = z
    · simpa only [if_pos hw] using hclose
    · simpa only [if_neg hw, sub_self, norm_zero] using (norm_nonneg (A - D)).trans hclose

#print axioms chosenSignedSingle
end Q484.JointCrystal
