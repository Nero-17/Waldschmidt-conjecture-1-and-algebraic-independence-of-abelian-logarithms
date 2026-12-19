import Q484.SignedFull.SingleMaskedDelete26

namespace Q484.CompareFull.Split
open scoped Classical

theorem singlePaidMaskLift43 {J G V F : Type} [Fintype J] [Fintype G] [Field F]
    {R : ℝ} (hr : 8 ≤ R) (except : V → Finset G)
    (count : ∀ v, (except v).card * ⌊R⌋₊^40 ≤ Fintype.card G)
    (v : V) (lift : Matrix (J × G) (J × G) F)
    (support : ∀ i j, i.2 ∉ except v → lift i j = 0) (c s : ℕ) :
    (lift.rank : ℝ) * R^31 ≤
      ((Fintype.card J * (Fintype.card G / ⌊R⌋₊^40) : ℕ) : ℝ) * R^31 +
      (Fintype.card (J × G) : ℝ) * (2*(c:ℝ)+2*(s:ℝ)) := by
  classical
  let mask := (Finset.univ (α := J)) ×ˢ except v
  let A : Matrix (J × G) ↥mask F := fun i a => if a.val = i then 1 else 0
  let B : Matrix ↥mask (J × G) F := fun a j => lift a.val j
  have fac : lift = A * B := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i ∈ mask
    · let a : ↥mask := ⟨i, hi⟩
      rw [Finset.sum_eq_single a]
      · simp [A, B, a]
      · intro b _ h
        have neq : b.val ≠ i := fun e => h (Subtype.ext e)
        simp [A, neq]
      · simp
    · have out : i.2 ∉ except v := by simpa [mask] using hi
      rw [support i j out]
      symm
      apply Finset.sum_eq_zero
      intro b _
      have neq : b.val ≠ i := fun e => hi (e ▸ b.property)
      simp [A, neq]
  have bound : lift.rank ≤ Fintype.card J * (Fintype.card G / ⌊R⌋₊^40) := by
    rw [fac]
    refine ((Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)).trans ?_
    rw [Fintype.card_coe]
    exact (singleMaskedDelete26 J hr except count).2 v
  have hR : 0 ≤ R := by linarith
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (by positivity)) (by positivity)

#print axioms singlePaidMaskLift43
end Q484.CompareFull.Split
