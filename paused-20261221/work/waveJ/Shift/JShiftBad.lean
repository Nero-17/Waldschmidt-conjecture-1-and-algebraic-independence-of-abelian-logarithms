import U08CommonShift
import Mathlib.Algebra.Polynomial.Roots

namespace Q484.Main
open Finset

theorem shift_bad_sum_le_natDegree
    {Sample Test K : Type} [Fintype Test] [Field K]
    (point : Sample → K) (hinj : Function.Injective point)
    (p : Test → Polynomial K) (hne : ∀ t, p t ≠ 0)
    (bad : Test → Finset Sample)
    (hz : ∀ t s, s ∈ bad t → (p t).eval (point s) = 0) :
    (∑ t, (bad t).card) ≤ ∑ t, (p t).natDegree := by
  classical
  apply Finset.sum_le_sum
  intro t _
  calc
    (bad t).card = ((bad t).image point).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (p t).roots.toFinset.card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hne t)).mpr (hz t s hs))
    _ ≤ (p t).roots.card := Multiset.toFinset_card_le _
    _ ≤ (p t).natDegree := Polynomial.card_roots' _

theorem common_shift_of_polynomial_tests
    {Sample Test Place Row Index K : Type}
    [Fintype Sample] [DecidableEq Sample] [Fintype Test]
    [Fintype Place] [DecidableEq Index] [Field K]
    (point : Sample → K) (hinj : Function.Injective point)
    (p : Test → Polynomial K) (hne : ∀ t, p t ≠ 0)
    (enough : (∑ t, (p t).natDegree) < Fintype.card Sample)
    (g : ℕ) (indices : Finset Index)
    (weight : Place → ℝ) (hw : ∀ v, 0 ≤ weight v)
    (cost : Sample → Finset Index → Place → ℝ)
    (proximity : Sample → Row → Place → Index → ℝ)
    (budget : ℝ)
    (cert : ∀ s, (∀ t, (p t).eval (point s) ≠ 0) →
      ∀ u ∈ indices.powersetCard (g+1),
        (∀ v, 0 ≤ cost s u v) ∧
        (∑ v, weight v * cost s u v) ≤ budget ∧
        ∀ x v, ∃ i ∈ u, proximity s x v i ≤ cost s u v) :
    ∃ s, (∀ t, (p t).eval (point s) ≠ 0) ∧ ∃ B : Place → ℝ,
      (∑ v, weight v * B v) ≤
        ((indices.powersetCard (g+1)).card : ℝ) * budget ∧
      ∀ x v, (indices.filter (fun i => B v < proximity s x v i)).card ≤ g := by
  classical
  let bad := fun t => univ.filter (fun s => (p t).eval (point s) = 0)
  have small := lt_of_le_of_lt (shift_bad_sum_le_natDegree point hinj p hne bad
    (fun _ _ hs => (mem_filter.mp hs).2)) enough
  have avoid : ∀ s, (∀ t, s ∉ bad t) → ∀ t, (p t).eval (point s) ≠ 0 :=
    fun s hs t h => hs t (mem_filter.mpr ⟨mem_univ s, h⟩)
  obtain ⟨s, hs, hB⟩ := common_shift_weighted_bound bad small g indices weight hw
    cost proximity budget (fun s hs => cert s (avoid s hs))
  exact ⟨s, avoid s hs, hB⟩

end Q484.Main
#print axioms Q484.Main.common_shift_of_polynomial_tests
