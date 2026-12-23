import Mathlib

open MeasureTheory Module
namespace Q484.ShiftU4
noncomputable section

theorem span_coordinates {b w : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin b)))
    (basis : OrthonormalBasis (Fin w) ℝ W)
    (L : Submodule ℤ W) [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.covolume (ZLattice.comap ℝ L basis.repr.toContinuousLinearEquiv.symm.toLinearMap)
      volume = ZLattice.covolume L volume ∧
    ∀ x : W, ‖(fun i : Fin b => (x.val i))‖ ≤ ‖basis.repr x‖ ∧
      ‖basis.repr x‖ ≤ Real.sqrt b * ‖(fun i : Fin b => (x.val i))‖ := by
  refine ⟨ZLattice.covolume_comap L volume volume
    (e := basis.repr.toContinuousLinearEquiv.symm) basis.measurePreserving_repr_symm, ?_⟩
  intro x
  rw [basis.repr.norm_map]
  change ‖(fun i : Fin b => x.val i)‖ ≤ ‖x.val‖ ∧
    ‖x.val‖ ≤ Real.sqrt b * ‖(fun i : Fin b => x.val i)‖
  constructor
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => PiLp.norm_apply_le x.val i
  · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg b)]
    calc
      _ ≤ ∑ _i : Fin b, ‖(fun i : Fin b => x.val i)‖ ^ 2 := by
        exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
          (norm_le_pi_norm (fun k : Fin b => x.val k) i) 2
      _ = _ := by simp

end
end Q484.ShiftU4
