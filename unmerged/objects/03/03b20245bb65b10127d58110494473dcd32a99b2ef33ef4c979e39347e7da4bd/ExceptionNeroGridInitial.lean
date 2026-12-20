import Q484.Crystal.ExceptionNeroCoordinateBasis
import Q484.Crystal.ExceptionNeroGridRead

namespace Q484.Crystal

/-- One algebraic initial vector is chosen before the stopped system.
It has a nonzero readout and forces the entire preimage into every
ground-defined subspace containing it, including all kernel directions. -/
theorem exceptionNeroGridInitial {I J H E : Type} [Field E] [NumberField E]
    [Algebra E ℂ] [Fintype I] [Fintype J]
    (ι : (I → E) →ₗ[E] (I → ℂ)) (κ : (J → E) →ₗ[E] (J → ℂ))
    (hi : ∀ v i, ι v i = algebraMap E ℂ (v i))
    (hk : ∀ v j, κ v j = algebraMap E ℂ (v j))
    (T : (I → ℂ) →ₗ[ℂ] (H → ℂ)) (t : (I → E) →ₗ[E] (H → E))
    (B : (J → ℂ) →ₗ[ℂ] (H → ℂ)) (b : (J → E) →ₗ[E] (H → E))
    (ht : ∀ v h, T (ι v) h = algebraMap E ℂ (t v h))
    (hb : ∀ v h, B (κ v) h = algebraMap E ℂ (b v h))
    (lift : LinearMap.range B ≤ LinearMap.range T) (y : J → ℂ) (hne : B y ≠ 0) :
    ∃ h : I → ℂ, (∀ i, IsAlgebraic ℚ (h i)) ∧ T h ∈ LinearMap.range B ∧ T h ≠ 0 ∧
      ∀ W : Submodule ℂ (I → ℂ), exceptionNeroReadoutRows ι W → h ∈ W →
        (LinearMap.range B).comap T ≤ W := by
  obtain ⟨n,v,span,ground⟩ := exceptionNeroCoordinateBasis ι _ _
    (exceptionNeroCoordinatePreimage ι κ hi hk T t B b ht hb)
  choose x hx using ground
  have values (i : Fin n) (j : H) : ∃ e : E, T (v i) j = algebraMap E ℂ e := by
    rw [hx]
    exact ⟨_,ht _ _⟩
  obtain ⟨j,hj,i,hn⟩ := exceptionNeroGridRead T _ lift v span values (B y) ⟨y,rfl⟩ hne
  obtain ⟨c,hc,sep⟩ := exceptionNeroPreimageWeights E v
  let h := ∑ l, c l • v l
  refine ⟨h,?_,?_,?_,?_⟩
  · intro r
    apply mem_algebraicClosure_iff.mp
    unfold h
    rw [Finset.sum_apply]
    apply (algebraicClosure ℚ ℂ).sum_mem
    intro l _
    rw [Pi.smul_apply,smul_eq_mul,hx,hi]
    apply (algebraicClosure ℚ ℂ).mul_mem (mem_algebraicClosure_iff.mpr (hc l))
    exact mem_algebraicClosure_iff.mpr
      (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ E ℂ) (Algebra.IsAlgebraic.isAlgebraic (x l r)))
  · change h ∈ (LinearMap.range B).comap T
    rw [← span]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self l))
  · intro hz
    apply hn
    exact sep ((LinearMap.proj j).comp T) hj (by
      change T h j = 0
      rw [hz]
      rfl) i
  intro W hw hW
  obtain ⟨A,ρ,r,rows,compat⟩ := hw
  rw [← span]
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  apply (rows _).mpr
  intro a
  exact sep (ρ a) (fun m => ⟨r a (x m), by rw [hx, compat]⟩) ((rows h).mp hW a) l

#print axioms exceptionNeroGridInitial
end Q484.Crystal


