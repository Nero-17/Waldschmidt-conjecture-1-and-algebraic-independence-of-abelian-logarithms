import Q484.Smooth.SimplexMass

namespace Q484.Height
open MvPolynomial Q484.Smooth
set_option maxHeartbeats 800000

theorem hpProductError {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B) (hg : ∀ i ∈ s, ‖g i‖ ≤ B)
    (herr : ∀ i ∈ s, ‖f i - g i‖ ≤ δ) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ s.card * δ * B^s.card := by
  classical
  have hb : 0 ≤ B := by linarith
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hf' := fun j (hj : j ∈ s) => hf j (Finset.mem_insert_of_mem hj)
    have hg' := fun j (hj : j ∈ s) => hg j (Finset.mem_insert_of_mem hj)
    have he := ih hf' hg' (fun j hj => herr j (Finset.mem_insert_of_mem hj))
    have hp : ‖∏ j ∈ s, g j‖ ≤ B^s.card := by
      rw [norm_prod]
      simpa using (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hg')
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, pow_succ]
    rw [show f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
      f i * ((∏ j ∈ s, f j) - (∏ j ∈ s, g j)) +
      (f i - g i) * (∏ j ∈ s, g j) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul (hf i (by simp)) he (norm_nonneg _) hb)
      (mul_le_mul (herr i (by simp)) hp (norm_nonneg _) hδ)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hB (show 0 ≤ δ * B^s.card by positivity)]

#print axioms hpProductError
end Q484.Height
