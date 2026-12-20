import Q484.MixedSlots.ThreeGridTransportCostN7
namespace Q484.MixedSlots
theorem threeGridMarkedPriceN7 {I W : Type*} [Fintype I]
    (δ : I → ℝ) (hd : ∀ i, 0 < δ i)
    (good : I → ℕ → W → Prop) (f : I → ℕ → W → ℂ)
    (bound : ∀ i, ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ w, good i N w →
      ‖f i N w‖ ≤ C / (δ i / (3 * N))^3) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i (N : ℕ), 0 < N → ∀ w, good i N w →
      ‖f i N w‖ ≤ M * (N : ℝ)^3 := by
  classical
  choose C hc h using bound
  let price (i : I) := C i * (3 / δ i)^3
  have pos (i : I) : 0 ≤ price i := by
    have hci := (zero_le_one : (0 : ℝ) ≤ 1).trans (hc i)
    have hdi := hd i
    unfold price
    positivity
  refine ⟨1 + ∑ i, price i, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => pos i), ?_⟩
  intro i N hn w hw
  have hi : price i ≤ ∑ j, price j :=
    Finset.single_le_sum (f := price) (fun j _ => pos j) (Finset.mem_univ i)
  calc
    ‖f i N w‖ ≤ C i / (δ i / (3 * N))^3 := h i N hn w hw
    _ = price i * (N : ℝ)^3 := by
      unfold price
      have hdi := (hd i).ne'
      have hni : (N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
      <;> ring
    _ ≤ (1 + ∑ j, price j) * (N : ℝ)^3 :=
      mul_le_mul_of_nonneg_right (hi.trans (le_add_of_nonneg_left zero_le_one)) (by positivity)

theorem threeGridPriceSevenN7
    (M B : ℝ) (n deg N : ℕ) (hM : 1 ≤ M) (hN : 0 < N) :
    Real.log (n : ℝ) + (deg : ℝ) * Real.log ((12*N^4 : ℕ) : ℝ) +
      Real.log B + (deg : ℝ) * Real.log (M * (N : ℝ)^3) =
    Real.log (n : ℝ) + Real.log B +
      (deg : ℝ) * (Real.log 12 + Real.log M + 7 * Real.log (N : ℝ)) := by
  have hp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have h12 : Real.log ((12*N^4 : ℕ) : ℝ) = Real.log 12 + 4 * Real.log (N : ℝ) := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  rw [h12, Real.log_mul hp.ne' (by positivity), Real.log_pow]
  push_cast
  ring
#print axioms threeGridMarkedPriceN7
#print axioms threeGridPriceSevenN7
end Q484.MixedSlots
