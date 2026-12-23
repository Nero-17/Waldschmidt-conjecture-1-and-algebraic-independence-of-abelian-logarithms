import ShiftU4Span
import Q484.Unnumbered.Intrinsic
open Module MeasureTheory
namespace Q484.ShiftU4

theorem projected_basis {b w : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin b)))
    (basis : OrthonormalBasis (Fin w) ℝ W)
    (L : Submodule ℤ W) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ v : Basis (Fin w) ℤ L,
      (∏ i, ‖(fun j : Fin b => (v i).val.val j)‖) ≤ (∏ i, ‖(v i : W)‖) ∧
      (∏ i, ‖(v i : W)‖) ≤ (2 / Real.sqrt 3) ^ (w * (w-1) / 2) *
        ZLattice.covolume L volume := by
  obtain ⟨_,hc⟩ := span_coordinates W basis L
  have hw : finrank ℝ W = w := by
    simpa using (finrank_eq_card_basis basis.toBasis)
  subst w
  obtain ⟨v,hv⟩ := Q484.Unnumbered.efficient_basis L
  refine ⟨v,Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_,hv⟩
  intro i _
  exact (hc (v i).val).1.trans_eq (basis.repr.norm_map _)

end Q484.ShiftU4
