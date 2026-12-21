import Q484.HeightFull.Rank61SinglePsiSum
import Q484.MixedFull.JetRowCosts
namespace Q484.HeightGrid
open Q484.Mixed Q484.Readout Q484.Height Q484.Crystal MvPolynomial NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 2500000

theorem rank61SinglePsiLocal {I J A T F : Type} [Field F] [NumberField F] [Fintype A]
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    {d D : ℕ} (f : Fin D ≃ Col I J) (e : Fin d ≃ SingleCol I J)
    (row col : J → I) (W : Col I J → A → MvPolynomial A F)
    (point : A → F) (terms : ℕ → Finset T) (q : ℕ → T → MvPolynomial A F)
    (index : ∀ h, T → Fin h → MarkParam I J) (c : I → F) (cut : ℕ) (k : Fin d → ℕ)
    (m : MarkParam I J →₀ ℕ) (b a : ℝ) (v : FinitePlace F) (σ : F →+* ℂ) :
    let π := e.symm ∘ collapseCol ∘ f
    let labels := (rank61Labels D (∑ i, k i)).filter (fun l => rank61Push π l = k)
    let value := (rank61SingleSymbolic f e row col W point (chosenPsiCut terms q index c cut) k).coeff m
    let entry := fun l => (jetCut ((chosenPsiSeries f row col W point terms q index l).layer c) cut).coeff m
    (∀ l, (∑ i, l i) = (∑ i, k i) → v (entry l) ≤ (2:ℝ)^b) →
    (∀ l, (∑ i, l i) = (∑ i, k i) → ‖σ (entry l)‖ ≤ (2:ℝ)^a) →
    v value ≤ (2:ℝ)^b ∧ ‖σ value‖ ≤ labels.card * (2:ℝ)^a := by
  intro π labels value entry hf ha
  have order (l) (hl : l ∈ labels) : (∑ i, l i) = (∑ i, k i) := by
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hl).1
    rw [← hw]
    exact wordIndex_sum _
  have hv : value = ∑ l ∈ labels, entry l := by
    unfold value
    rw [rank61SinglePsiSum, MvPolynomial.coeff_sum]
  rw [hv,map_sum σ]
  constructor
  · have bound (t : Finset (Fin D → ℕ)) (ht : t ⊆ labels) :
        v (∑ l ∈ t, entry l) ≤ (2:ℝ)^b := by
      induction t using Finset.induction_on with
      | empty => rw [Finset.sum_empty, map_zero]; positivity
      | @insert i t hi ih =>
        rw [Finset.sum_insert hi]
        exact (map_add_le_max v _ _).trans (max_le
          (hf i (order i (ht (Finset.mem_insert_self i t))))
          (ih (fun _ h => ht (Finset.mem_insert_of_mem h))))
    exact bound labels (Finset.Subset.refl _)
  · refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=labels) fun l hl => ha l (order l hl))

#print axioms rank61SinglePsiLocal
end Q484.HeightGrid