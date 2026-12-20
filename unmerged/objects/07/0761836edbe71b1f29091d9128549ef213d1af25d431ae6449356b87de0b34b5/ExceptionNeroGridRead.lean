import Q484.Crystal.ExceptionNeroPreimage
namespace Q484.Crystal

/-- One grid coordinate witnesses nonvanishing before the generic algebraic
weights are chosen. The same coordinate evaluates all source generators. -/
theorem exceptionNeroGridRead {I J U E : Type} [Field E] [Algebra E ℂ]
    [AddCommGroup U] [Module ℂ U] (T : U →ₗ[ℂ] (J → ℂ))
    (B : Submodule ℂ (J → ℂ)) (lift : B ≤ LinearMap.range T)
    (v : I → U) (span : Submodule.span ℂ (Set.range v) = B.comap T)
    (defined : ∀ i j, ∃ e : E, T (v i) j = algebraMap E ℂ e)
    (y : J → ℂ) (hy : y ∈ B) (hne : y ≠ 0) :
    ∃ j : J, (∀ i, ∃ e : E, (LinearMap.proj j : (J → ℂ) →ₗ[ℂ] ℂ) (T (v i)) =
      algebraMap E ℂ e) ∧ ∃ i, T (v i) j ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  refine ⟨j,fun i => defined i j,?_⟩
  obtain ⟨x,hx⟩ := lift hy
  have mem : x ∈ Submodule.span ℂ (Set.range v) := by
    rw [span,Submodule.mem_comap,hx]
    exact hy
  by_contra! hz
  let r := (LinearMap.proj j : (J → ℂ) →ₗ[ℂ] ℂ).comp T
  have sub : Submodule.span ℂ (Set.range v) ≤ LinearMap.ker r := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (hz i)
  have h : T x j = 0 := LinearMap.mem_ker.mp (sub mem)
  rw [hx] at h
  exact hj h

#print axioms exceptionNeroGridRead
end Q484.Crystal
