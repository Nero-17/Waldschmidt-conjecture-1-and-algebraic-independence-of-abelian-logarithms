import Q484.MixedFull.TrueTowerFixedSample

namespace Q484.Mixed
open scoped Classical

theorem trimSampleCard {R : ℝ} (hr : 2 ≤ R) :
    ((⌈R^31⌉₊^2 : ℕ) : ℝ) ≤ R^64 := by
  have hp : 1 ≤ R^31 := one_le_pow₀ (by linarith)
  have hu : (⌈R^31⌉₊ : ℝ) ≤ R^32 := by
    rw [pow_succ R 31]
    exact (show (⌈R^31⌉₊ : ℝ) ≤ R^31 * 2 by
      linarith only [hp, Nat.ceil_lt_add_one (zero_le_one.trans hp)]).trans
        (mul_le_mul_of_nonneg_left hr (zero_le_one.trans hp))
  rw [Nat.cast_pow, show 64 = 32*2 from rfl, pow_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hu _

theorem trimSampleBad {X : Type} {s S : Finset X} (sub : s ⊆ S)
    (p : X → Prop) [DecidablePred p] {c : ℕ} (h : (S.filter p).card ≤ c) :
    (s.filter p).card ≤ min c s.card :=
  le_min ((Finset.card_le_card (Finset.filter_subset_filter p sub)).trans h)
    (Finset.card_le_card (Finset.filter_subset _ _))

theorem trimSample {X V W : Type} [Add X] [DecidableEq X] {R : ℝ} (hr : 2 ≤ R)
    {S : Finset X} {size c : ℕ} (hp : size^2 ≤ S.card) (hr' : R^31 ≤ (size:ℝ))
    (bad : V → Finset X) (bad' : W → Finset X)
    (hf : ∀ l x, (S.filter fun y => x+y ∈ bad l).card ≤ c)
    (ha : ∀ l x, (S.filter fun y => x+y ∈ bad' l).card ≤ c) :
    ∃ s : Finset X, s ⊆ S ∧ s.Nonempty ∧ s.card = ⌈R^31⌉₊^2 ∧
      (s.card:ℝ) ≤ R^64 ∧ R^31 ≤ (⌈R^31⌉₊:ℝ) ∧ min c s.card ≤ s.card ∧
      (∀ l x, (s.filter fun y => x+y ∈ bad l).card ≤ min c s.card) ∧
      (∀ l x, (s.filter fun y => x+y ∈ bad' l).card ≤ min c s.card) := by
  obtain ⟨s,sub,eq⟩ := Finset.exists_subset_card_eq
    ((Nat.pow_le_pow_left (Nat.ceil_le.mpr hr') 2).trans hp)
  refine ⟨s,sub,?_,eq,by rw [eq]; exact trimSampleCard hr,Nat.le_ceil _,min_le_right _ _,?_,?_⟩
  · rw [← Finset.card_pos, eq]
    exact pow_pos (Nat.ceil_pos.mpr (pow_pos (by linarith : 0 < R) 31)) _
  · exact fun l x => trimSampleBad sub _ (hf l x)
  · exact fun l x => trimSampleBad sub _ (ha l x)

end Q484.Mixed

