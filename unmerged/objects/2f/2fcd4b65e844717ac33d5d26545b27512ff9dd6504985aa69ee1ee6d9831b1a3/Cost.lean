import Q484.Unnumbered.Hadamard
import Q484.Unnumbered.Volume

noncomputable section
open Module
namespace Q484.Unnumbered

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : Submodule ℤ E} {b w : ℕ}
  (a : E →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin b)) (v : Basis (Fin w) ℤ L)

def basisCost : ℝ := ∏ j, ‖fun i : Fin b => a (v j : E) i‖

theorem basisCost_nonneg : 0 ≤ basisCost a v :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

theorem basisCost_le : basisCost a v ≤ ∏ j, ‖(v j : E)‖ := by
  unfold basisCost
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
  intro j _
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  exact (PiLp.norm_apply_le (a (v j : E)) i).trans_eq (a.norm_map _)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DiscreteTopology L] [IsZLattice ℝ L]

theorem covolume_le_basisCost :
    ZLattice.covolume L ≤ (Real.sqrt b)^w * basisCost a v := by
  have hw : finrank ℝ E = w := by
    simpa using finrank_eq_card_basis (v.ofZLatticeBasis ℝ)
  let e := (stdOrthonormalBasis ℝ E).reindex (finCongr hw)
  rw [covolume_orthonormal_matrix L v e]
  exact hadamard e (fun j => (v j : E)) a
    (fun j => ‖fun i : Fin b => a (v j : E) i‖) (fun _ => norm_nonneg _)
    (fun j i => norm_le_pi_norm (fun k : Fin b => a (v j : E) k) i)

end Q484.Unnumbered
#print axioms Q484.Unnumbered.covolume_le_basisCost
