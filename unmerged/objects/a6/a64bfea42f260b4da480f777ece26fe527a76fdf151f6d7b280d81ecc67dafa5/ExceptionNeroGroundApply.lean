import Q484.Crystal.ExceptionNeroCoordinateExpansions

namespace Q484.Crystal
variable {L I H : Type} [Field L] [Algebra L ℂ] [Fintype I]

theorem exceptionNeroGroundApplyRow (ι : (I → L) →ₗ[L] (I → ℂ))
    (hi : ∀ v i, ι v i = algebraMap L ℂ (v i))
    (R : (I → ℂ) →ₗ[ℂ] ℂ) (r : (I → L) →ₗ[L] L)
    (hr : ∀ v, R (ι v) = algebraMap L ℂ (r v))
    (η : ℂ →ₗ[L] ℂ) (v : I → ℂ) :
    η (R v) = R (fun i => η (v i)) := by
  obtain ⟨n,β,F,_,hv⟩ := exceptionNeroCoordinateExpansions ι hi v
  have pull (a : ℂ) (b : L) :
      η (a * algebraMap L ℂ b) = η a * algebraMap L ℂ b := by
    simpa only [Algebra.smul_def,mul_comm] using η.map_smul b a
  have eq : (fun i => η (v i)) = ∑ j, η (β j) • ι (F j) := by
    funext i
    rw [hv]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hi,map_sum,pull]
  rw [eq,hv]
  simp only [map_sum,map_smul,hr,smul_eq_mul,pull]

theorem exceptionNeroGroundApply (ι : (I → L) →ₗ[L] (I → ℂ))
    (hi : ∀ v i, ι v i = algebraMap L ℂ (v i))
    (T : (I → ℂ) →ₗ[ℂ] (H → ℂ)) (t : (I → L) →ₗ[L] (H → L))
    (ht : ∀ v h, T (ι v) h = algebraMap L ℂ (t v h))
    (η : ℂ →ₗ[L] ℂ) (v : I → ℂ) (h : H) :
    η (T v h) = T (fun i => η (v i)) h :=
  exceptionNeroGroundApplyRow ι hi ((LinearMap.proj h).comp T)
    ((LinearMap.proj h).comp t) (fun x => ht x h) η v

theorem exceptionNeroGroundApplyMem (ι : (I → L) →ₗ[L] (I → ℂ))
    (hi : ∀ v i, ι v i = algebraMap L ℂ (v i))
    (W : Submodule ℂ (I → ℂ)) (hw : exceptionNeroReadoutRows ι W)
    (η : ℂ →ₗ[L] ℂ) (v : I → ℂ) (hv : v ∈ W) :
    (fun i => η (v i)) ∈ W := by
  obtain ⟨A,R,r,rows,compat⟩ := hw
  apply (rows _).mpr
  intro a
  rw [← exceptionNeroGroundApplyRow ι hi (R a) (r a) (compat a) η v,
    (rows v).mp hv a,map_zero]

#print axioms exceptionNeroGroundApply
#print axioms exceptionNeroGroundApplyMem
end Q484.Crystal
