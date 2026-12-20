import Q484.QuantFull.SourceProjection
namespace Q484.QuantTheta
open scoped Classical
set_option maxHeartbeats 1500000

variable (I : Type) [Fintype I] {A W : Type} [Fintype A] [DecidableEq A]
    (chart cut : Finset A) (bad : W → Finset A) {R : ℝ}
    (hr : 1 ≤ R)
    (hchart : chart.card * ⌊R⌋₊^40 ≤ Fintype.card A)
    (hcut : cut.card * ⌊R⌋₊^40 ≤ Fintype.card A)
    (hbad : ∀ w, (bad w).card * ⌊R⌋₊^40 ≤ Fintype.card A)
include hr hchart hcut hbad

theorem threeDeleted :
    ∃ deleted : ℕ,
      (∀ w, Fintype.card I * (chart ∪ cut ∪ bad w).card ≤ deleted) ∧
      deleted * ⌊R⌋₊^31 ≤ 3 * Fintype.card (I × A) ∧
      (deleted:ℝ) * R^31 ≤ (Fintype.card (I × A):ℝ) * ((3*2^31:ℕ):ℝ) := by
  have hf : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hr)
  let deleted := 3 * Fintype.card (I × A) / ⌊R⌋₊^40
  have hd : deleted * ⌊R⌋₊^31 ≤ 3 * Fintype.card (I × A) :=
    (Nat.mul_le_mul_left deleted (Nat.pow_le_pow_right hf (by decide : 31 ≤ 40))).trans
      (Nat.div_mul_le_self _ _)
  refine ⟨deleted, ?_, hd, ?_⟩
  · intro w
    apply (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < ⌊R⌋₊) 40)).mpr
    rw [Nat.mul_assoc, Fintype.card_prod, mul_left_comm 3]
    apply Nat.mul_le_mul_left
    have hc := (Finset.card_union_le (chart ∪ cut) (bad w)).trans
      (Nat.add_le_add_right (Finset.card_union_le chart cut) _)
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [Nat.add_mul,Nat.add_mul]
    have hb := hbad w
    omega
  · have hf' : (1:ℝ) ≤ ⌊R⌋₊ := by exact_mod_cast hf
    have hR : R ≤ 2 * (⌊R⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one R]
    have hd' : (deleted:ℝ) * (⌊R⌋₊:ℝ)^31 ≤ 3 * (Fintype.card (I × A):ℝ) := by
      exact_mod_cast hd
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hr) hR 31)
      (Nat.cast_nonneg deleted)).trans ?_
    rw [mul_pow, mul_left_comm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ (2:ℝ)^31)).trans (by apply le_of_eq; ring)

theorem threeSourceDeleted {C : ℝ} {rk c : ℕ}
    (hrk : (rk:ℝ) * R^31 ≤ (Fintype.card (I × A):ℝ) * (2*(c:ℝ)))
    (hc : ((3*2^31:ℕ):ℝ) + 2*c ≤ C * R) :
    ∃ deleted : ℕ,
      (∀ w, Fintype.card I * (chart ∪ cut ∪ bad w).card ≤ deleted) ∧
      deleted * ⌊R⌋₊^31 ≤ 3 * Fintype.card (I × A) ∧
      ((deleted+rk:ℕ):ℝ) ≤ C*(R^30)⁻¹*Fintype.card (I × A) := by
  obtain ⟨deleted,h,hfloor,hreal⟩ := threeDeleted I chart cut bad hr hchart hcut hbad
  exact ⟨deleted,h,hfloor,sourceDeleted (zero_lt_one.trans_le hr) hreal hrk hc⟩

#print axioms threeSourceDeleted
end Q484.QuantTheta

