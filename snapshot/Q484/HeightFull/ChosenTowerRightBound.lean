import Q484.HeightFull.ChosenTowerLocal
open Q484.Height Q484.HeightGrid Q484.Upper Q484.Crystal Q484.CrystalFull
namespace Q484.Signed.Direct
theorem chosenTowerRightBound {I J : Type} [Fintype I] (p : ℕ) [hp : Fact p.Prime]
    (x : MarkParam I J → ℚ_[p]) :
    ∃ A : ℕ, (∀ i, ‖x (.inr i)‖ ≤ (p:ℝ)^A) ∧
      ∀ {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] (i : I),
      ‖algebraMap ℚ_[p] K (x (.inr i))‖ ≤ (p:ℝ)^A := by
  classical
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨A,hA⟩ := pow_unbounded_of_one_lt (∑ i : I, ‖x (.inr i)‖) h
  have hr (i : I) : ‖x (.inr i)‖ ≤ (p:ℝ)^A :=
    (Finset.single_le_sum (f := fun j : I => ‖x (.inr j)‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ i)).trans hA.le
  refine ⟨A,hr,?_⟩
  intro K _ _ i
  rw [norm_algebraMap']
  exact hr i
#print axioms chosenTowerRightBound
end Q484.Signed.Direct
