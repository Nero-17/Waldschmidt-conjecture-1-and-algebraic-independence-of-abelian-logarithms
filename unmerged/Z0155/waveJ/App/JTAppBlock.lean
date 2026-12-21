import JSAppFreq

namespace Q484.Tensor
open Q484.Stopping
open scoped Classical

section
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {z : ι → ℂ}
    {i : ι} {δ R : ℝ} {w : ℂ}

private theorem block_prod_mono {u v : ι → ℝ}
    (hu : ∀ j ∈ s, 0 ≤ u j) (huv : ∀ j ∈ s, u j ≤ v j) :
    (∏ j ∈ s, u j) ≤ ∏ j ∈ s, v j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hmem : j ∈ insert j t := Finset.mem_insert_self _ _
    have ht : ∀ k ∈ t, 0 ≤ u k := fun k hk => hu k (Finset.mem_insert_of_mem hk)
    exact mul_le_mul (huv j hmem)
      (ih ht (fun k hk => huv k (Finset.mem_insert_of_mem hk)))
      (Finset.prod_nonneg ht) ((hu j hmem).trans (huv j hmem))

theorem lagrange_denominator_lower
    (hδ : 0 ≤ δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖z i - z j‖)
    (hi : i ∈ s) :
    δ ^ (s.erase i).card ≤ ‖∏ j ∈ s.erase i, (z i - z j)‖ := by
  rw [norm_prod, ← Finset.prod_const]
  refine block_prod_mono (fun _ _ => hδ) ?_
  intro j hj
  obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
  exact hsep i hi j hjs hne.symm

theorem lagrange_denominator_lower_card
    (hδ : 0 ≤ δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖z i - z j‖)
    (hi : i ∈ s) :
    δ ^ (s.card - 1) ≤ ‖∏ j ∈ s.erase i, (z i - z j)‖ := by
  simpa only [Finset.card_erase_of_mem hi] using lagrange_denominator_lower hδ hsep hi

theorem lagrange_denominator_inv_upper
    (hδ : 0 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖z i - z j‖)
    (hi : i ∈ s) :
    ‖(∏ j ∈ s.erase i, (z i - z j))⁻¹‖ ≤ 1 / δ ^ (s.erase i).card := by
  rw [norm_inv, ← one_div]
  exact one_div_le_one_div_of_le (pow_pos hδ _) (lagrange_denominator_lower hδ.le hsep hi)

theorem lagrange_denominator_inv_upper_card
    (hδ : 0 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖z i - z j‖)
    (hi : i ∈ s) :
    ‖(∏ j ∈ s.erase i, (z i - z j))⁻¹‖ ≤ 1 / δ ^ (s.card - 1) := by
  simpa only [Finset.card_erase_of_mem hi] using lagrange_denominator_inv_upper hδ hsep hi

theorem lagrange_basis_norm_le
    (hδ : 0 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖z i - z j‖)
    (hw : ∀ j ∈ s, ‖w - z j‖ ≤ R) (hi : i ∈ s) :
    ‖∏ k ∈ s.erase i, (w - z k) / (z i - z k)‖ ≤ (R / δ) ^ (s.card - 1) := by
  rw [norm_prod, ← Finset.card_erase_of_mem hi, ← Finset.prod_const]
  refine block_prod_mono (fun _ _ => norm_nonneg _) ?_
  intro k hk
  obtain ⟨hne, hks⟩ := Finset.mem_erase.mp hk
  rw [norm_div]
  exact (div_le_div_of_nonneg_right (hw k hks) (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left ((norm_nonneg _).trans (hw k hks))
      hδ (hsep i hi k hks hne.symm))

theorem lagrange_sum_norm_le
    (hδ : 0 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖z i - z j‖)
    (hw : ∀ j ∈ s, ‖w - z j‖ ≤ R) (a : ι → ℂ) :
    ‖∑ i ∈ s, a i * ∏ k ∈ s.erase i, (w - z k) / (z i - z k)‖ ≤
      (∑ i ∈ s, ‖a i‖) * (R / δ) ^ (s.card - 1) := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (lagrange_basis_norm_le hδ hsep hw hi) (norm_nonneg _)

theorem lagrange_sum_norm_le_uniform
    (hδ : 0 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖z i - z j‖)
    (hw : ∀ j ∈ s, ‖w - z j‖ ≤ R)
    (a : ι → ℂ) {M : ℝ} (ha : ∀ i ∈ s, ‖a i‖ ≤ M) :
    ‖∑ i ∈ s, a i * ∏ k ∈ s.erase i, (w - z k) / (z i - z k)‖ ≤
      (s.card : ℝ) * M * (R / δ) ^ (s.card - 1) := by
  rcases s.eq_empty_or_nonempty with hs | ⟨i, hi⟩
  · simp [hs]
  refine (lagrange_sum_norm_le hδ hsep hw a).trans ?_
  apply mul_le_mul_of_nonneg_right
  · simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum ha
  · exact pow_nonneg (div_nonneg ((norm_nonneg _).trans (hw i hi)) hδ.le) _
end

variable {N m : ℕ} [NeZero N] [NeZero m]

theorem rect_block_interpolate25
    (hm : m ∣ N) (H : ℤ) (τ b : ℂ) (hb : b.im ≠ 0)
    (s : Finset (Multiplicative ((Fin 3 × Fin 3) → ZMod N)))
    (block : ∀ f ∈ s, ∀ g ∈ s, latticePair (rectSubgroup hm H) f =
      latticePair (rectSubgroup hm H) g)
    (a : Multiplicative ((Fin 3 × Fin 3) → ZMod N) → ℂ)
    {k : Multiplicative ((Fin 3 × Fin 3) → ZMod N)} (hk : k ∈ s) :
    let f := latticeNode (fun t : Fin 3 × Fin 3 => sepZ τ b t.1 t.2)
    (∑ i ∈ s, a i * ∏ j ∈ s.erase i, (f k - f j) / (f i - f j)) = a k := by
  intro f
  rw [Finset.sum_eq_single_of_mem k hk]
  · rw [Finset.prod_div_distrib, rect_block_cardinal25 hm H τ b hb s block hk hk,
      if_pos rfl, mul_one]
  · intro i hi hik
    rw [Finset.prod_div_distrib, rect_block_cardinal25 hm H τ b hb s block hi hk,
      if_neg (Ne.symm hik), mul_zero]

theorem rect_block_interpolate_bound25
    (hm : m ∣ N) (H : ℤ) (τ b : ℂ) (hb : b.im ≠ 0)
    (s : Finset (Multiplicative ((Fin 3 × Fin 3) → ZMod N)))
    (block : ∀ f ∈ s, ∀ g ∈ s, latticePair (rectSubgroup hm H) f =
      latticePair (rectSubgroup hm H) g)
    (a : Multiplicative ((Fin 3 × Fin 3) → ZMod N) → ℂ)
    (w : ℂ) (R M : ℝ) (ha : ∀ i ∈ s, ‖a i‖ ≤ M) :
    let f := latticeNode (fun t : Fin 3 × Fin 3 => sepZ τ b t.1 t.2)
    (∀ j ∈ s, ‖w - f j‖ ≤ R) →
    ‖∑ i ∈ s, a i * ∏ j ∈ s.erase i, (w - f j) / (f i - f j)‖ ≤
      (s.card : ℝ) * M * (R / (((N / m : ℕ) : ℝ) * ‖b‖ * min 1 |b.im|)) ^ (s.card - 1) := by
  intro f hw
  have hq : 0 < N / m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hm) (NeZero.pos m)
  have hn : b ≠ 0 := by
    intro h
    apply hb
    simp [h]
  have hp : 0 < ((N / m : ℕ) : ℝ) * ‖b‖ * min 1 |b.im| :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hq) (norm_pos_iff.mpr hn))
      (lt_min zero_lt_one (abs_pos.mpr hb))
  exact lagrange_sum_norm_le_uniform hp
    (fun i hi j hj hij => rect_sep hm H τ b i j (block i hi j hj) hij.symm) hw a ha

end Q484.Tensor
