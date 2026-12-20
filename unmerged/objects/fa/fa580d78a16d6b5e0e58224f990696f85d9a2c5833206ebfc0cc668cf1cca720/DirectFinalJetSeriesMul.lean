import Q484.SignedFull.DirectFinalJetConvSeries
namespace Q484.Signed.Direct
open Q484.Mixed Q484.Smooth Q484.Arch MvPowerSeries
variable {n : ℕ} {Y K : Type} [Fintype Y] [DecidableEq Y] [CommSemiring K]

private theorem seriesJet_apply (J : ℕ) (A : Y → (Fin n → ℕ) → K) (i j : JetIndex n J × Y) :
    productJet J A i j = if i.2 = j.2 ∧ j.1.val ≤ i.1.val then A j.2 (i.1.val - j.1.val) else 0 := by
  unfold productJet shiftedJet
  rw [Matrix.of_apply]
  split
  · next h => exact (if_pos (show i.2 = j.2 ∧ j.1.val ≤ i.1.val from h)).symm
  · next h => exact (if_neg (show ¬ (i.2 = j.2 ∧ j.1.val ≤ i.1.val) from h)).symm

theorem productJet_convolution_mul (J : ℕ) (A B : Y → (Fin n → ℕ) → K) :
    productJet J (fun t => jetConvolution (A t) (B t)) = productJet J A * productJet J B := by

  ext i j : 1
  rw [Matrix.mul_apply]
  simp only [seriesJet_apply]
  by_cases h : i.2 = j.2 ∧ j.1.val ≤ i.1.val
  · rw [if_pos h]
    symm
    let p := fun k : JetIndex n J × Y =>
      (i.2 = k.2 ∧ k.1.val ≤ i.1.val) ∧ (k.2 = j.2 ∧ j.1.val ≤ k.1.val)
    have aux (k : JetIndex n J × Y) :
        (if i.2 = k.2 ∧ k.1.val ≤ i.1.val then A k.2 (i.1.val - k.1.val) else 0) *
          (if k.2 = j.2 ∧ j.1.val ≤ k.1.val then B j.2 (k.1.val - j.1.val) else 0) =
        if p k then A k.2 (i.1.val - k.1.val) * B j.2 (k.1.val - j.1.val) else 0 := by
      unfold p
      split_ifs <;> simp_all
    simp only [aux]
    rw [← Finset.sum_filter]
    unfold jetConvolution
    refine Finset.sum_bij (fun k _ => k.1.val - j.1.val) ?_ ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_Iic.mpr (tsub_le_tsub_right (Finset.mem_filter.mp hk).2.1.2 _)
    · intro k hk l hl he
      have h₁ := (Finset.mem_filter.mp hk).2
      have h₂ := (Finset.mem_filter.mp hl).2
      refine Prod.ext (Subtype.ext ?_) (h₁.2.1.trans h₂.2.1.symm)
      rw [← tsub_add_cancel_of_le h₁.2.2,he,tsub_add_cancel_of_le h₂.2.2]
    · intro b hb
      have hle : b + j.1.val ≤ i.1.val := by
        exact (add_le_add_left (Finset.mem_Iic.mp hb) _).trans_eq (tsub_add_cancel_of_le h.2)
      have hj : (∑ a, (b + j.1.val) a) < J :=
        lt_of_le_of_lt (Finset.sum_le_sum fun a _ => hle a) i.1.property
      refine ⟨(⟨b + j.1.val,hj⟩,j.2),Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,⟨h.1,hle⟩,rfl,le_add_self⟩,?_⟩
      exact add_tsub_cancel_right _ _
    · intro k hk
      have hh := (Finset.mem_filter.mp hk).2
      rw [hh.2.1,tsub_tsub,add_tsub_cancel_of_le hh.2.2]
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with ha hb
    · exact (h ⟨ha.1.trans hb.1,hb.2.trans ha.2⟩).elim
    all_goals simp
theorem productJet_series_mul (J : ℕ) (A B : Y → MvPowerSeries (Fin n) K) :
    productJet J (fun t k => coeff (Finsupp.equivFunOnFinite.symm k) (A t * B t)) =
      productJet J (fun t k => coeff (Finsupp.equivFunOnFinite.symm k) (A t)) *
      productJet J (fun t k => coeff (Finsupp.equivFunOnFinite.symm k) (B t)) := by
  rw [← productJet_convolution_coeff_mul]
  exact productJet_convolution_mul J _ _

#print axioms productJet_series_mul
end Q484.Signed.Direct


