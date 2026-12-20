import Mathlib

namespace Q484.MovingCompare
open scoped Classical

private theorem pairArchSupportN6 {I K : Type} [Fintype I] [Field K]
    (A : Matrix I I K) (s : Finset I) (hz : ∀ i, i ∉ s → ∀ j, A i j = 0) :
    A.rank ≤ s.card := by
  classical
  let L : Matrix I (↥s) K := Matrix.of fun i j => if i = j.val then 1 else 0
  let B : Matrix (↥s) I K := Matrix.of fun i j => A i.val j
  have e : A = L * B := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases h : i ∈ s
    · rw [Finset.sum_eq_single (⟨i,h⟩ : ↥s)]
      · simp [L,B]
      · intro b _ hb
        have hn : i ≠ b.val := fun he => hb (Subtype.ext he.symm)
        simp [L,hn]
      · simp
    · rw [hz i h j]
      symm
      apply Finset.sum_eq_zero
      intro b _
      have hn : i ≠ b.val := fun he => h (he.symm ▸ b.property)
      simp [L,hn]
  rw [e]
  exact (Matrix.rank_mul_le_left L B).trans (by simpa using L.rank_le_card_width)

theorem pairArchRowsN6 {I K R U : Type} [Fintype I] [DecidableEq I] [Field K]
    (τ : K →+* ℂ) (raw : U → Matrix I I K) (ideal : R → U → Matrix I I ℂ)
    (corr : Matrix I I K) (bad c : ℕ) (rad ε : ℝ) (hr : 0 ≤ rad) (he : 0 ≤ ε)
    (rows : R → U → Finset I) (hc : ∀ r u, (rows r u).card ≤ bad)
    (bound : ∀ r u i, i ∉ rows r u → ∀ j, ‖τ (raw u i j) - ideal r u i j‖ ≤ ε)
    (s : Finset I) (hs : ∀ i, i ∉ s → ∀ j, corr i j = (1 : Matrix I I K) i j)
    (fee : (s.card : ℝ)*rad^31 ≤ (Fintype.card I : ℝ)*(2*(c:ℝ))) :
    (∀ r u, ∃ A E : Matrix I I ℂ, (raw u).map τ = ideal r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε) ∧
    ((1-corr).rank:ℝ)*rad^31 ≤ (Fintype.card I : ℝ)*(2*(c:ℝ)) := by
  classical
  constructor
  · intro r u
    let D := (raw u).map τ - ideal r u
    let A : Matrix I I ℂ := Matrix.of fun i j => if i ∈ rows r u then D i j else 0
    refine ⟨A,D-A,?_,(pairArchSupportN6 A (rows r u) ?_).trans (hc r u),?_⟩
    · unfold D
      abel
    · intro i hi j
      simp [A,hi]
    · intro i j
      by_cases hi : i ∈ rows r u
      · simpa [A,hi] using he
      · simpa [A,hi,D] using bound r u i hi j
  · have h := pairArchSupportN6 (1-corr) s (by
      intro i hi j
      rw [Matrix.sub_apply,hs i hi j,sub_self])
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (pow_nonneg hr 31)).trans fee

#print axioms pairArchRowsN6
end Q484.MovingCompare
