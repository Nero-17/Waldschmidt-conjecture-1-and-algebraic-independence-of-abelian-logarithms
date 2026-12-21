import JActualTower1752Pull
namespace Q484.Curve

theorem tower1814Span {F Tangent : Type*} [Field F]
    [AddCommGroup Tangent] [Module F Tangent]
    {I : Type*} [Fintype I] (C : I → Type*) [∀ i, AddCommGroup (C i)] [∀ i, Module F (C i)]
    (df : ∀ i, C i →ₗ[F] Tangent)
    (span : (⨆ i, LinearMap.range (df i)) = ⊤) :
    Function.Surjective (fun v : ∀ i, C i => ∑ i, df i (v i)) := by
  classical
  let total : (∀ i, C i) →ₗ[F] Tangent :=
    { toFun := fun v => ∑ i, df i (v i)
      map_add' := by
        intro x y
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }
  have cover : (⨆ i, LinearMap.range (df i)) ≤ LinearMap.range total := by
    apply iSup_le
    intro i u hu
    obtain ⟨x,rfl⟩ := hu
    refine ⟨Pi.single i x, ?_⟩
    change ∑ j, df j ((Pi.single i x : ∀ k, C k) j) = df i x
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ h
      rw [Pi.single_eq_of_ne h, map_zero]
    · simp
  rw [span] at cover
  intro v
  exact cover (show v ∈ (⊤ : Submodule F Tangent) from trivial)

theorem tower1814Pull {F : Type*} [Field F]
    {Invariant Regular Tangent : Type*} [AddCommGroup Invariant] [Module F Invariant]
    [AddCommGroup Regular] [Module F Regular] [AddCommGroup Tangent] [Module F Tangent]
    {I : Type*} [Fintype I] (C : I → Type*) [∀ i, AddCommGroup (C i)] [∀ i, Module F (C i)]
    (atIdentity : Invariant →ₗ[F] (Tangent →ₗ[F] F))
    (detect : Function.Injective atIdentity)
    (eval : ∀ i, Regular →ₗ[F] (C i →ₗ[F] F))
    (df : ∀ i, C i →ₗ[F] Tangent)
    (span : (⨆ i, LinearMap.range (df i)) = ⊤)
    (pull : Invariant →ₗ[F] Regular)
    (chain : ∀ w i v, eval i (pull w) v = atIdentity w (df i v)) :
    Function.Injective pull :=
  tower1752Pull C atIdentity detect eval df (tower1814Span C df span) pull chain

#print axioms tower1814Pull
end Q484.Curve
