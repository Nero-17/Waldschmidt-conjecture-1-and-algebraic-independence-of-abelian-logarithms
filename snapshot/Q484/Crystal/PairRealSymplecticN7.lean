import Q484.Crystal.PairRealCupN7

namespace Q484.JointCrystal
open Module

variable {K H : Type} [Field K] [AddCommGroup H] [Module K H]

noncomputable def pairRealAreaN7 (b : Basis (Fin 2) K H) : H →ₗ[K] H →ₗ[K] K :=
  (b.coord 0).smulRight (b.coord 1) - (b.coord 1).smulRight (b.coord 0)

theorem pairRealAreaAltN7 (b : Basis (Fin 2) K H) (x : H) :
    pairRealAreaN7 b x x = 0 := by
  change b.coord 0 x * b.coord 1 x - b.coord 1 x * b.coord 0 x = 0
  rw [mul_comm,sub_self]

theorem pairRealAreaNormN7 (b : Basis (Fin 2) K H) :
    pairRealAreaN7 b (b 0) (b 1) = 1 := by
  change b.coord 0 (b 0) * b.coord 1 (b 1) - b.coord 1 (b 0) * b.coord 0 (b 1) = 1
  simp [Basis.coord_apply]

theorem pairRealSymplecticN7 {C α : Type} [AddCommGroup C] [Module K C]
    {Z : α → Type} [∀ i, AddCommGroup (Z i)] [∀ i, Module K (Z i)]
    (w : ∀ i, Basis (Fin 2) K (Z i)) (t : Fin 2 → α)
    (refBasis : Basis (Fin 2) K H) (a₀ : Module.Dual K C ≃ₗ[K] H)
    (comparison : ∀ r, C ≃ₗ[K] Z (t r))
    (crysCup : Module.Dual K C →ₗ[K] Module.Dual K C →ₗ[K] K)
    (μ : K)
    (reference : ∀ x y, pairRealAreaN7 refBasis (a₀ x) (a₀ y) = μ * crysCup x y)
    (moving : ∀ r x y, pairRealAreaN7 (w (t r)).dualBasis x y =
      μ * crysCup ((comparison r).dualMap x) ((comparison r).dualMap y)) :
    ∃ cup : H →ₗ[K] H →ₗ[K] K, (∀ y, cup y y = 0) ∧
      cup (refBasis 0) (refBasis 1) = 1 ∧
      ∀ r, cup (a₀ ((comparison r).dualMap ((w (t r)).dualBasis 0)))
        (a₀ ((comparison r).dualMap ((w (t r)).dualBasis 1))) = 1 := by
  refine ⟨pairRealAreaN7 refBasis, pairRealAreaAltN7 refBasis,
    pairRealAreaNormN7 refBasis, fun r => ?_⟩
  rw [reference, ← moving r]
  exact pairRealAreaNormN7 _

#print axioms pairRealSymplecticN7
end Q484.JointCrystal
