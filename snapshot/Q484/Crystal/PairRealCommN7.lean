import Q484.Crystal.PairRealFixedDualN7

namespace Q484.JointCrystal
open Module MulOpposite

theorem pairRealCommN7 {K D H : Type} [Field K] [CharZero K] [Ring D] [Algebra ℚ D]
    [AddCommGroup H] [Module K H] [Module ℚ H] [IsScalarTower ℚ K H]
    {α : Type} {E : α → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    [∀ i, Module ℚ (E i)] [∀ i, IsScalarTower ℚ K (E i)]
    (ρ₀ : D →ₐ[ℚ] Module.End K H) (ρ : ∀ i, D →ₐ[ℚ] Module.End K (E i))
    (t : Fin 2 → α) (comparison : ∀ r, H →ₗ[K] E (t r))
    (natural : ∀ r d x, comparison r (ρ₀ d x) = ρ (t r) d (comparison r x)) :
    ∀ r d, (pairRealFixedPullN7 ρ₀ d).comp (comparison r).dualMap =
      (comparison r).dualMap.comp (pairRealFixedPullN7 (ρ (t r)) d) := by
  intro r d
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro x
  exact congrArg φ (natural r d.unop x)

#print axioms pairRealCommN7
end Q484.JointCrystal
