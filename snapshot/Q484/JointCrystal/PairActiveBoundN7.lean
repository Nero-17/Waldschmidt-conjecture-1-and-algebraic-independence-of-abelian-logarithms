import Q484.CompareFull.ExpandAlphabet
import Q484.Smooth.GlobalShiftIdealBound

namespace Q484.MovingCompare
open Q484.CompareFull Q484.Smooth Q484.Stopping Q484.Arch Matrix

theorem pairActiveBoundN7 {β G K : Type} [Fintype β] [DecidableEq β]
    [Group G] [Fintype G] [DecidableEq G] [Field K]
    {k d m N slots : ℕ} [NeZero N] (τ : K →+* ℂ) (J₀ : ℕ)
    (χ : Fin k × β → G → G →* Kˣ) (q : Fin k × β → G → Fin d → ZMod N)
    (hq : ∀ r, Function.Bijective (q r)) (M : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (idx : Fin slots ≃ Fin k × β × Fin d) (p : Fin k → β × Fin d)
    (z : Fin k → ℤ) (hz : ∀ a, (z a).natAbs ≤ m)
    {C : ℝ} (hM : ∀ a i, (∑ j, ‖M a i j‖) ≤ C)
    (r : Fin k × β) (x y : JetIndex d J₀ × G) :
    ‖globalShiftIdeal τ J₀ χ q hq (fun u => M u.1) idx
      (activeShift (activeEmbedding idx p) z) r x y‖ ≤ Real.exp ((d:ℝ)*(C*m)) := by
  refine globalShiftIdeal_bound τ J₀ χ q hq (fun u => M u.1) idx
    (activeShift (activeEmbedding idx p) z) ?_ r x y
  intro u
  let f := activeFrequency (m := m) idx p z u
  have hf (j : Fin d) :
      ‖-(activeShift (activeEmbedding idx p) z (idx.symm (u.1,u.2,j)) : ℂ)‖ ≤ (m:ℝ) := by
    rw [← activeFrequency_val idx p z hz u j, norm_neg, Complex.norm_intCast]
    have hi : |f.val j| ≤ (m : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr (f.property j)
    exact_mod_cast hi
  refine le_trans (b := ∑ _i : Fin d, C * (m:ℝ)) (Finset.sum_le_sum ?_) (by simp)
  intro i _
  rw [Matrix.mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := (∑ j, ‖M u.1 i j‖) * (m:ℝ)) ?_
    (mul_le_mul_of_nonneg_right (hM u.1 i) (by positivity))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hf j) (norm_nonneg _)

#print axioms pairActiveBoundN7
end Q484.MovingCompare
