import Mathlib

namespace Q484.Unnumbered
open Filter
open scoped Classical
set_option maxHeartbeats 1800000

def CompressedEntryN6 (E : ℕ) (F W : ℝ) : Prop :=
  0 < E ∧ ∃ (n : ℕ) (j : Fin n → ℤ) (c : Fin n → ℤ),
    (∑ i, |(c i : ℝ)|) ≤ (2:ℝ)^(9*E) ∧
    F = (∑ i, if -(30*(E:ℤ)) ≤ j i ∧ j i < 20*(E:ℤ) then (2:ℝ)^(j i) * c i else 0) ∧
    ∃ a : ℤ, |(∑ i, (2:ℝ)^(j i) * c i) - W - (2:ℝ)^(20*E) * a| ≤ 1/(2:ℝ)^(20*E)

theorem compressed_entryN6 {E : ℕ} {F W : ℝ} (data : CompressedEntryN6 E F W) :
    ∃ a : ℤ, |F - W - (2:ℝ)^(20*E) * a| ≤ 1/(2:ℝ)^(19*E) := by
  obtain ⟨hE,n,j,c,count,rfl,a,err⟩ := data
  let high := fun i => if 20*(E:ℤ) ≤ j i then (2:ℤ)^((j i - 20*(E:ℤ)).toNat) * c i else 0
  let low := fun i => if j i < -(30*(E:ℤ)) then (2:ℝ)^(j i) * c i else 0
  let mid := fun i => if -(30*(E:ℤ)) ≤ j i ∧ j i < 20*(E:ℤ) then (2:ℝ)^(j i) * c i else 0
  have split (i : Fin n) : (2:ℝ)^(j i) * c i =
      mid i + low i + (2:ℝ)^(20*E) * (high i : ℝ) := by
    unfold mid low high
    by_cases h : 20*(E:ℤ) ≤ j i
    · rw [if_neg (by omega), if_neg (by omega), if_pos h]
      push_cast
      rw [zero_add, zero_add, ← mul_assoc, ← pow_add]
      have eq : j i = ((20*E + (j i - 20*(E:ℤ)).toNat : ℕ) : ℤ) := by omega
      exact congrArg (fun z : ℝ => z * c i) ((congrArg (fun k : ℤ => (2:ℝ)^k) eq).trans (zpow_natCast _ _))
    · rw [if_neg h]
      by_cases l : j i < -(30*(E:ℤ))
      · rw [if_neg (by omega), if_pos l]; simp
      · rw [if_pos (by omega), if_neg l]; simp
  have small : |∑ i, low i| ≤ 1/(2:ℝ)^(21*E) := by
    calc
      _ ≤ ∑ i, |low i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (1/(2:ℝ)^(30*E)) * |(c i : ℝ)| := by
        apply Finset.sum_le_sum
        intro i _
        unfold low
        split_ifs with h
        · rw [abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^(j i))]
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          rw [one_div, ← zpow_natCast, ← zpow_neg]
          exact zpow_le_zpow_right₀ (by norm_num) (by omega)
        · rw [abs_zero]; positivity
      _ ≤ 1/(2:ℝ)^(30*E) * 2^(9*E) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left count (by positivity)
      _ = _ := by
        rw [show 30*E = 21*E + 9*E by omega, pow_add]
        field_simp
  simp_rw [split] at err
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at err
  refine ⟨a - ∑ i, high i, ?_⟩
  change |(∑ i, mid i) - W - (2:ℝ)^(20*E) * ((a - ∑ i, high i : ℤ) : ℝ)| ≤ _
  rw [Int.cast_sub, Int.cast_sum]
  have hsmall := small.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 20*E ≤ 21*E by omega)))
  have join : 1/(2:ℝ)^(20*E) + 1/(2:ℝ)^(20*E) ≤ 1/(2:ℝ)^(19*E) := by
    have h := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 19*E+1 ≤ 20*E by omega))
    rw [pow_succ] at h
    linarith [show 1/((2:ℝ)^(19*E)*2) * 2 = 1/(2:ℝ)^(19*E) by field_simp]
  rw [abs_le] at err hsmall ⊢
  constructor <;> linarith

theorem appBSecondN6 {ι : Type} {l : Filter ι} (E : ι → ℕ) (U : ι → Type*)
    (F W : ∀ i, U i → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (data : ∀ᶠ i in l, ∀ u : U i, ∀ x y, CompressedEntryN6 (E i) (F i u x y) (W i u x y)) :
    ∀ᶠ i in l, ∀ u : U i, ∀ x y, ∃ a : ℤ,
      |F i u x y - W i u x y - (2:ℝ)^(20*E i) * a| ≤ 1/(2:ℝ)^(19*E i) :=
  data.mono fun _ h u x y => compressed_entryN6 (h u x y)

#print axioms appBSecondN6
end Q484.Unnumbered
