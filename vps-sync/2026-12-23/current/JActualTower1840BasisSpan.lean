import JActualTower1814Span
namespace Q484.Curve

theorem tower1840BasisSpan {F Tangent I J : Type*} [Field F]
    [AddCommGroup Tangent] [Module F Tangent] [Fintype I]
    (C : I → Type*) [∀ i, AddCommGroup (C i)] [∀ i, Module F (C i)]
    (df : ∀ i, C i →ₗ[F] Tangent) (basis : Module.Basis J F Tangent)
    (hit : ∀ j, ∃ i, ∃ v : C i, df i v = basis j) :
    (⨆ i, LinearMap.range (df i)) = ⊤ ∧
    Function.Surjective (fun v : ∀ i, C i => ∑ i, df i (v i)) := by
  have h : (⨆ i, LinearMap.range (df i)) = ⊤ := by
    apply top_unique
    rw [← basis.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    obtain ⟨i,v,hv⟩ := hit j
    exact (le_iSup (fun k => LinearMap.range (df k)) i)
      (show basis j ∈ LinearMap.range (df i) from ⟨v,hv⟩)
  exact ⟨h, tower1814Span C df h⟩

#print axioms tower1840BasisSpan
end Q484.Curve
