import Mathlib

namespace Q484.Curve

variable {F K V α β : Type*} [Field F] [Field K] [Algebra F K]
  [AddCommGroup V] [Module F V]

theorem n7_chart_scalar_coordinates
    (T : V ≃ₗ[F] (α → F)) (U : V ≃ₗ[F] (β → F))
    (TK : (α → K) ≃ₗ[K] (β → K))
    (compat : ∀ v, TK (fun i => algebraMap F K (T v i)) =
      fun j => algebraMap F K (U v j)) :
    (∀ x : α → F, TK (fun i => algebraMap F K (x i)) =
      fun j => algebraMap F K ((T.symm.trans U) x j)) ∧
    (∀ y : β → F, TK.symm (fun j => algebraMap F K (y j)) =
      fun i => algebraMap F K ((U.symm.trans T) y i)) := by
  constructor
  · intro x
    simpa only [LinearEquiv.trans_apply, T.apply_symm_apply] using compat (T.symm x)
  · intro y
    apply TK.injective
    rw [TK.apply_symm_apply]
    simpa only [LinearEquiv.trans_apply, U.apply_symm_apply] using (compat (U.symm y)).symm

theorem n7_chart_scalar_matrix [Fintype α] [DecidableEq α]
    (T : V ≃ₗ[F] (α → F)) (U : V ≃ₗ[F] (β → F)) (v : V) (j : β) :
    algebraMap F K (U v j) =
      ∑ i, algebraMap F K (T v i) *
        algebraMap F K (U (T.symm (Pi.single i 1)) j) := by
  classical
  have h : (∑ i, T v i • (Pi.single i 1 : α → F)) = T v := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have he := congrArg (fun x => algebraMap F K (U (T.symm x) j)) h
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    map_mul, T.symm_apply_apply] using he.symm

end Q484.Curve
