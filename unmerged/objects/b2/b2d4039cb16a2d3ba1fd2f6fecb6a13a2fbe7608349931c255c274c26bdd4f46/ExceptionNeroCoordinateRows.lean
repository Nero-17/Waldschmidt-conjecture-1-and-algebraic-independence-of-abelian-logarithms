import Q484.Crystal.ExceptionNeroCoordinateExpansions
namespace Q484.Crystal
variable {L K I J : Type} [Field L] [Field K] [Algebra L K] [Fintype I] [Fintype J]

theorem exceptionNeroCoordinateRows (ι : (I → L) →ₗ[L] (I → K))
    (hi : ∀ v i, ι v i = algebraMap L K (v i)) (r : (I → L) →ₗ[L] L) :
    ∃ ρ : (I → K) →ₗ[K] K, ∀ v, ρ (ι v) = algebraMap L K (r v) := by
  classical
  let e (i : I) : I → L := fun j => if i = j then 1 else 0
  refine ⟨∑ i, algebraMap L K (r (e i)) • (LinearMap.proj i : (I → K) →ₗ[K] K), ?_⟩
  intro v
  have hv : (∑ i, v i • e i) = v := by
    funext j
    simp [Finset.sum_apply, e]
  conv_rhs => rw [← hv, map_sum, map_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    hi, map_smul, smul_eq_mul, map_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem exceptionNeroCoordinateImage (ι : (I → L) →ₗ[L] (I → K))
    (κ : (J → L) →ₗ[L] (J → K))
    (hi : ∀ v i, ι v i = algebraMap L K (v i))
    (hk : ∀ v j, κ v j = algebraMap L K (v j))
    (T : (I → K) →ₗ[K] (J → K)) (t : (I → L) →ₗ[L] (J → L))
    (ht : ∀ d, T (ι d) = κ (t d))
    (W : Submodule K (I → K)) (hw : exceptionNeroReadoutRows ι W) :
    exceptionNeroReadoutRows κ (W.map T) :=
  exceptionNeroGroundImage ι κ (exceptionNeroCoordinateExpansions ι hi)
    (exceptionNeroCoordinateExpansions κ hk) (exceptionNeroCoordinateRows κ hk) T t ht W hw

#print axioms exceptionNeroCoordinateImage
end Q484.Crystal
