import JActualTower1752Chart
namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] sectionAlgebra

theorem tower1752Pull {F : Type*} [Field F]
    {Invariant Regular Tangent : Type*} [AddCommGroup Invariant] [Module F Invariant]
    [AddCommGroup Regular] [Module F Regular] [AddCommGroup Tangent] [Module F Tangent]
    {I : Type*} [Fintype I] (C : I → Type*) [∀ i, AddCommGroup (C i)] [∀ i, Module F (C i)]
    (atIdentity : Invariant →ₗ[F] (Tangent →ₗ[F] F))
    (detect : Function.Injective atIdentity)
    (eval : ∀ i, Regular →ₗ[F] (C i →ₗ[F] F))
    (df : ∀ i, C i →ₗ[F] Tangent)
    (onto : Function.Surjective (fun v : ∀ i, C i => ∑ i, df i (v i)))
    (pull : Invariant →ₗ[F] Regular)
    (chain : ∀ w i v, eval i (pull w) v = atIdentity w (df i v)) :
    Function.Injective pull := by
  intro w w' h
  apply detect
  apply LinearMap.ext
  intro v
  obtain ⟨u, rfl⟩ := onto v
  change atIdentity w (∑ i, df i (u i)) = atIdentity w' (∑ i, df i (u i))
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← chain, ← chain, h]

theorem tower1752PullChart {F K : Type} [Field F] [Field K] [Algebra F K]
    (X : Over (Spec (.of F))) (U : X.left.Opens)
    [IsDomain Γ(X.left, U)] [Algebra Γ(X.left, U) K] [IsFractionRing Γ(X.left, U) K]
    [IsScalarTower F Γ(X.left, U) K]
    {Regular Fiber : Type*} [AddCommGroup Regular] [Module F Regular]
    [AddCommGroup Fiber] [Module F Fiber] [Module K Fiber] [IsScalarTower F K Fiber]
    (generic : Regular →ₗ[F] Fiber) (inj : Function.Injective generic)
    (dt : Fiber) (nonzero : dt ≠ 0)
    (regular : ∀ w, ∃ s : Γ(X.left,U), generic w = algebraMap Γ(X.left,U) K s • dt)
    {Invariant Tangent : Type*} [AddCommGroup Invariant] [Module F Invariant]
    [AddCommGroup Tangent] [Module F Tangent]
    {I : Type*} [Fintype I] (C : I → Type*) [∀ i, AddCommGroup (C i)] [∀ i, Module F (C i)]
    (atIdentity : Invariant →ₗ[F] (Tangent →ₗ[F] F))
    (detect : Function.Injective atIdentity)
    (eval : ∀ i, Regular →ₗ[F] (C i →ₗ[F] F))
    (df : ∀ i, C i →ₗ[F] Tangent)
    (onto : Function.Surjective (fun v : ∀ i, C i => ∑ i, df i (v i)))
    (pull : Invariant →ₗ[F] Regular)
    (chain : ∀ w i v, eval i (pull w) v = atIdentity w (df i v)) :
    ∃ forms : Invariant →ₗ[F] Γ(X.left,U), Function.Injective forms ∧
      ∀ w s, forms w = s ↔ generic (pull w) = algebraMap Γ(X.left,U) K s • dt := by
  obtain ⟨triv, ht, formula⟩ := tower1752Chart X U generic inj dt nonzero regular
  exact ⟨triv.comp pull, ht.comp (tower1752Pull C atIdentity detect eval df onto pull chain),
    fun w => formula (pull w)⟩

#print axioms tower1752PullChart
end Q484.Curve
