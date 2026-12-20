import Q484.Crystal.ExceptionNeroCoordinateRows

namespace Q484.Crystal

variable {L K I J H : Type} [Field L] [Field K] [Algebra L K] [Fintype I] [Fintype J]

theorem exceptionNeroCoordinatePreimage
    (ι : (I → L) →ₗ[L] (I → K)) (κ : (J → L) →ₗ[L] (J → K))
    (hi : ∀ v i, ι v i = algebraMap L K (v i))
    (hk : ∀ v j, κ v j = algebraMap L K (v j))
    (T : (I → K) →ₗ[K] (H → K)) (t : (I → L) →ₗ[L] (H → L))
    (B : (J → K) →ₗ[K] (H → K)) (b : (J → L) →ₗ[L] (H → L))
    (ht : ∀ v h, T (ι v) h = algebraMap L K (t v h))
    (hb : ∀ v h, B (κ v) h = algebraMap L K (b v h)) :
    Submodule.span K (ι '' ((LinearMap.range b).comap t : Set (I → L))) =
      (LinearMap.range B).comap T := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy⟩ := (show t x ∈ LinearMap.range b from hx)
    refine ⟨κ y,?_⟩
    funext h
    rw [hb,ht,hy]
  intro x hx
  obtain ⟨y,hy⟩ := (show T x ∈ LinearMap.range B from hx)
  let e : ((I ⊕ J) → L) →ₗ[L] ((I ⊕ J) → K) :=
    LinearMap.pi fun a => (Algebra.linearMap L K).comp (LinearMap.proj a)
  obtain ⟨n,β,F,ind,hF⟩ := exceptionNeroCoordinateExpansions e
    (fun _ _ => rfl) (Sum.elim x y)
  let X (j : Fin n) (i : I) := F j (.inl i)
  let Y (j : Fin n) (i : J) := F j (.inr i)
  have ex : x = ∑ j, β j • ι (X j) := by
    funext i
    have h := congrFun hF (.inl i)
    simp only [Finset.sum_apply,Pi.smul_apply,hi] at h ⊢
    exact h
  have ey : y = ∑ j, β j • κ (Y j) := by
    funext i
    have h := congrFun hF (.inr i)
    simp only [Finset.sum_apply,Pi.smul_apply,hk] at h ⊢
    exact h
  rw [ex,ey,map_sum,map_sum] at hy
  rw [ex]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨X j,?_,rfl⟩
  change t (X j) ∈ LinearMap.range b
  refine ⟨Y j,?_⟩
  funext h
  have hz := congrFun hy h
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,hb,ht,smul_eq_mul] at hz
  have eq : ∑ k, (b (Y k) h - t (X k) h) • β k = 0 := by
    simp only [Algebra.smul_def,map_sub,sub_mul,Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    simpa only [mul_comm] using hz
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp ind
    (fun k => b (Y k) h - t (X k) h) eq j)

#print axioms exceptionNeroCoordinatePreimage
end Q484.Crystal

