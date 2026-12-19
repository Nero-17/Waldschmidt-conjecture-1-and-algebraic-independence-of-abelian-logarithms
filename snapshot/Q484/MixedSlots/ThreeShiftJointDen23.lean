import Q484.MixedSlots.ThreeGridMovingJointDenN7
import Q484.Smooth.IdealNorm

namespace Q484.MixedSlots
open Q484.Smooth
open scoped NumberField

theorem threeShiftJointDen23 {F Y I R W : Type} [Field F] [NumberField F]
    [Fintype Y] [Fintype I] (rowDen : Y → Ideal (𝓞 F))
    (hne : ∀ y, rowDen y ≠ ⊥) (left : R → W → Matrix I I F)
    (corr : Matrix I I F) :
    let den := ∏ y, rowDen y
    den ≠ ⊥ ∧ normalizedLogNorm den = ∑ y, normalizedLogNorm (rowDen y) ∧
    ((∀ r w i j t, ∃ y, IdealClears (rowDen y) (left r w i t * corr t j)) →
      ∀ r w i j, IdealClears den ((left r w * corr) i j)) := by
  classical
  intro den
  refine ⟨?_, ?_, ?_⟩
  · change (∏ y, rowDen y) ≠ 0
    exact Finset.prod_ne_zero_iff.mpr (fun y _ => hne y)
  · simpa only [pow_one, Nat.cast_one, one_mul] using
      normalizedLogNorm_prod_pow rowDen Finset.univ 1 (fun y _ => hne y)
  · intro clear r w i j
    rw [Matrix.mul_apply]
    apply IdealClears.sum
    intro t _
    obtain ⟨y, hy⟩ := clear r w i j t
    apply hy.restrict
    change (∏ a, rowDen a) ≤ rowDen y
    rw [← Finset.mul_prod_erase Finset.univ rowDen (Finset.mem_univ y)]
    exact Ideal.mul_le_left

#print axioms threeShiftJointDen23
end Q484.MixedSlots
