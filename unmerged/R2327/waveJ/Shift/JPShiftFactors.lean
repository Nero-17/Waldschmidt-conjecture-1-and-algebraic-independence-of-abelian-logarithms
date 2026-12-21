import JMShiftIncidence
namespace Q484.Local
open Finset
open scoped Classical
theorem shift_factor_bound {Factor Test Sample : Type}
    [Fintype Factor] [Fintype Test] [Fintype Sample]
    (family : Factor → Test → Finset Sample) (N C : ℕ)
    (h : ∀ f, (∑ t, (family f t).card) * N^2 ≤
      Fintype.card Test * C * Fintype.card Sample) :
    (∑ p : Factor × Test, (family p.1 p.2).card) * N^2 ≤
      Fintype.card (Factor × Test) * C * Fintype.card Sample := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine (Finset.sum_le_sum (fun f _ => h f)).trans_eq ?_
  simp [Fintype.card_prod, mul_assoc]
theorem shift_factor_subset_count {Factor : Type} [Fintype Factor]
    (draws g : ℕ) :
    Fintype.card (Factor × ShiftSubsetTest draws (g+1)) =
      Fintype.card Factor * draws.choose (g+1) := by
  rw [Fintype.card_prod]
  change Fintype.card Factor * Fintype.card ↥((univ : Finset (Fin draws)).powersetCard (g+1)) = _
  simp only [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
end Q484.Local
#print axioms Q484.Local.shift_factor_bound
#print axioms Q484.Local.shift_factor_subset_count
