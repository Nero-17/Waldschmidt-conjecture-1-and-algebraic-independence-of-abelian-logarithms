import Q484.SignedFull.SingleJointRootFamily33

namespace Q484.CompareFull.Split

/-- Conjugacy on the fibre above the specified complex embedding of L. -/
theorem singleRootFiber43 {L F : Type} [Field L] [NumberField L] [Algebra L ℂ]
    [Field F] [NumberField F] [Algebra L F] [FiniteDimensional L F] [IsGalois L F]
    (τ σ : F →ₐ[ℚ] ℂ)
    (hτ : ∀ a : L, τ (algebraMap L F a) = algebraMap L ℂ a)
    (hσ : ∀ a : L, σ (algebraMap L F a) = algebraMap L ℂ a) :
    ∃ g : F ≃ₐ[L] F, ∀ a, σ a = τ (g a) := by
  letI : Algebra F ℂ := τ.toRingHom.toAlgebra
  letI : IsScalarTower L F ℂ :=
    IsScalarTower.of_algebraMap_eq fun a => (hτ a).symm
  let s : F →ₐ[L] ℂ := { σ.toRingHom with commutes' := hσ }
  refine ⟨s.restrictNormal' F, fun a => ?_⟩
  first
  | exact (s.restrictNormal_commutes F a).symm
  | exact s.restrictNormal_commutes F a

#print axioms singleRootFiber43
end Q484.CompareFull.Split
