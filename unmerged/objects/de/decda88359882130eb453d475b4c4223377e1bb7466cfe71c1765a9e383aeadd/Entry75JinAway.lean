import Q484.Readout.RowFiniteIdeal
import Q484.HeightFull.ChosenIdealClear

namespace Q484.SingleCrystal
open Q484.Local Q484.Readout Q484.HeightGrid Q484.Smooth NumberField MvPolynomial
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

theorem entry75JinAway (recv : Finset (FinitePlace F)) (b c : FinitePlace F → ℝ)
    (hb : ∀ v, 0 ≤ b v) (hc : ∀ v ∈ recv, 0 ≤ c v)
    {away localCost cost : ℝ}
    (cb : ∀ s, coefficientCost s b (fun _ => 0) ≤ away)
    (cc : (∑ v ∈ recv, c v / (Module.finrank ℚ F : ℝ)) ≤ localCost)
    (budget : away + localCost ≤ cost) :
    ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ normalizedLogNorm D ≤ cost ∧
      ∀ x : F, (∀ v : FinitePlace F, v ∉ recv → v x ≤ Real.exp (b v)) →
        (∀ v : FinitePlace F, v ∈ recv → v x ≤ Real.exp (c v)) → IdealClears D x := by
  let f := fun v => if v ∈ recv then c v else b v
  have hf : ∀ v, 0 ≤ f v := by
    intro v
    unfold f
    split
    · exact hc v ‹_›
    · exact hb v
  have fee : ∀ s, coefficientCost s f (fun _ => 0) ≤ cost := by
    intro s
    have h := cb (s.filter fun v => v ∉ recv)
    simp only [coefficientCost, mul_zero, Finset.sum_const_zero, add_zero] at h ⊢
    rw [← Finset.sum_filter_add_sum_filter_not s (fun v => v ∈ recv), add_comm]
    refine (add_le_add ?_ ?_).trans (le_trans (add_le_add h cc) budget)
    · exact le_of_eq (Finset.sum_congr rfl fun v hv => by
        rw [show f v = b v from if_neg (Finset.mem_filter.mp hv).2])
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun v hv =>
        congrArg (fun x : ℝ => x / (Module.finrank ℚ F : ℝ))
          (show f v = c v from if_pos (Finset.mem_filter.mp hv).2))) ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun v hv => (Finset.mem_filter.mp hv).2)
        (fun v hv _ => div_nonneg (hc v hv) (Nat.cast_nonneg _))
  obtain ⟨D,hD,ht,clear⟩ := rowFiniteIdeal f (fun _ => 0) hf (fun _ => le_rfl) fee
  refine ⟨D,hD,ht,fun x ha hr => clear x ?_⟩
  intro v
  unfold f
  split
  · exact hr v ‹_›
  · exact ha v ‹_›

theorem entry75JinAwayRaw {X Z : Type} (raw : Z → Matrix X X F)
    (recv : Finset (FinitePlace F)) (b c : FinitePlace F → ℝ)
    (hb : ∀ v, 0 ≤ b v) (hc : ∀ v ∈ recv, 0 ≤ c v)
    {away localCost cost arch : ℝ}
    (cb : ∀ s, coefficientCost s b (fun _ => 0) ≤ away)
    (cc : (∑ v ∈ recv, c v / (Module.finrank ℚ F : ℝ)) ≤ localCost)
    (budget : away + localCost ≤ cost)
    (ha : ∀ v : FinitePlace F, v ∉ recv → ∀ z i j, v (raw z i j) ≤ Real.exp (b v))
    (hr : ∀ v : FinitePlace F, v ∈ recv → ∀ z i j, v (raw z i j) ≤ Real.exp (c v))
    (hi : ∀ z (σ : F →+* ℂ) i j, ‖σ (raw z i j)‖ ≤ (2:ℝ)^arch) :
    ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ normalizedLogNorm D ≤ cost ∧
      (∀ z i j, IdealClears D (raw z i j)) ∧
      ∀ z (σ : F →+* ℂ) i j, ‖σ (raw z i j)‖ ≤ (2:ℝ)^arch := by
  obtain ⟨D,hD,ht,clear⟩ := entry75JinAway recv b c hb hc cb cc budget
  exact ⟨D,hD,ht,fun z i j => clear _ (fun v h => ha v h z i j)
    (fun v h => hr v h z i j),hi⟩

theorem entry75JinAwayJet {W X Z V : Type} (P : W → Z → Matrix X X (MvPolynomial V F))
    (recv : Finset (FinitePlace F)) (b c : FinitePlace F → ℝ)
    (hb : ∀ v, 0 ≤ b v) (hc : ∀ v ∈ recv, 0 ≤ c v)
    {away localCost cost : ℝ}
    (cb : ∀ s, coefficientCost s b (fun _ => 0) ≤ away)
    (cc : (∑ v ∈ recv, c v / (Module.finrank ℚ F : ℝ)) ≤ localCost)
    (budget : away + localCost ≤ cost)
    (ha : ∀ v : FinitePlace F, v ∉ recv → ∀ w z i j m, v ((P w z i j).coeff m) ≤ Real.exp (b v))
    (hr : ∀ v : FinitePlace F, v ∈ recv → ∀ w z i j m, v ((P w z i j).coeff m) ≤ Real.exp (c v)) :
    ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ normalizedLogNorm D ≤ cost ∧
      ∀ w z i j, gridIdealClear D (P w z i j) := by
  obtain ⟨D,hD,ht,clear⟩ := entry75JinAway recv b c hb hc cb cc budget
  exact ⟨D,hD,ht,fun w z i j m => clear _ (fun v h => ha v h w z i j m)
    (fun v h => hr v h w z i j m)⟩

#print axioms entry75JinAwayRaw
#print axioms entry75JinAwayJet
end Q484.SingleCrystal
