import JActualTower1602Multi
namespace Q484.Curve

theorem tower1840Detect {F Tangent I : Type*} [Field F]
    [AddCommGroup Tangent] [Module F Tangent]
    (C : I → Type*) [∀ i, AddCommGroup (C i)] [∀ i, Module F (C i)]
    (df : ∀ i, C i →ₗ[F] Tangent)
    (hdetect : ∀ l : Tangent →ₗ[F] F, (∀ i v, l (df i v) = 0) → l = 0) :
    (⨆ i, LinearMap.range (df i)) = ⊤ := by
  apply top_unique
  intro x _
  apply (detected_by_annihilators (⨆ i, LinearMap.range (df i)) x).mp
  intro l hl
  have hzero : l = 0 := by
    apply hdetect
    intro i v
    apply LinearMap.mem_ker.mp
    apply hl
    exact (le_iSup (fun j => LinearMap.range (df j)) i)
      (show df i v ∈ LinearMap.range (df i) from ⟨v, rfl⟩)
  rw [hzero]
  rfl

#print axioms tower1840Detect
end Q484.Curve
