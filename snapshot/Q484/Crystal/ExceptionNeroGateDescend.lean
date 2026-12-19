import Q484.Crystal.ExceptionNeroCoordinatePreimage

namespace Q484.Crystal
variable {L K H J : Type} [Field L] [Field K] [Algebra L K]

theorem exceptionNeroGateDescend (F : J → H → L) (x : H → L)
    (h : (fun i => algebraMap L K (x i)) ∈
      Submodule.span K (Set.range fun j i => algebraMap L K (F j i))) :
    x ∈ Submodule.span L (Set.range F) := by
  classical
  obtain ⟨n,c,Y,hy⟩ := Submodule.mem_span_set'.mp h
  choose a ha using fun j => (Y j).property
  let e : (Option (Fin n) → L) →ₗ[L] (Option (Fin n) → K) :=
    LinearMap.pi fun i => (Algebra.linearMap L K).comp (LinearMap.proj i)
  obtain ⟨m,β,V,ind,hV⟩ := exceptionNeroCoordinateExpansions e
    (fun _ _ => rfl) (fun i => Option.elim i 1 c)
  have one : (1 : K) = ∑ b, β b * algebraMap L K (V b none) := by
    simpa only [Option.elim,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,e,LinearMap.pi_apply,
      LinearMap.comp_apply,LinearMap.proj_apply,Algebra.linearMap_apply] using congrFun hV none
  obtain ⟨b,hb⟩ : ∃ b, V b none ≠ 0 := by
    by_contra! hn
    simp [hn] at one
  have hc (j : Fin n) : c j = ∑ l, β l * algebraMap L K (V l (some j)) := by
    simpa only [Option.elim,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,e,LinearMap.pi_apply,
      LinearMap.comp_apply,LinearMap.proj_apply,Algebra.linearMap_apply] using congrFun hV (some j)
  have eq : V b none • x = ∑ j, V b (some j) • F (a j) := by
    funext i
    have hi := congrFun hy i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← ha,hc,Finset.sum_mul] at hi
    rw [Finset.sum_comm] at hi
    have aux : ∑ l, (V l none * x i - ∑ j, V l (some j) * F (a j) i) • β l = 0 := by
      simp only [Algebra.smul_def,map_sub,map_mul,map_sum,sub_mul,Finset.sum_sub_distrib,
        Finset.sum_mul]
      apply sub_eq_zero.mpr
      have hh := congrArg (fun z => z * algebraMap L K (x i)) one
      simp only [one_mul,Finset.sum_mul] at hh
      exact (show _ = algebraMap L K (x i) by
        simpa only [mul_assoc,mul_left_comm,mul_comm] using hh.symm).trans
          (by simpa only [mul_assoc,mul_left_comm,mul_comm] using hi.symm)
    simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp ind _ aux b)
  have mem : V b none • x ∈ Submodule.span L (Set.range F) := by
    rw [eq]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a j,rfl⟩)
  simpa only [inv_smul_smul₀ hb] using
    (Submodule.span L (Set.range F)).smul_mem (V b none)⁻¹ mem

#print axioms exceptionNeroGateDescend
end Q484.Crystal
