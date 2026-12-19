import Q484.MixedSlots.ThreeGridBetaRead
namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve.Affine

theorem descendThreeInjectionN7 {K M F G : Type} [Field K] [Field M] [Field F]
    [Algebra K M] [Algebra K F] [DecidableEq M] [AddCommGroup G]
    (W : WeierstrassCurve.Affine K) (E₁ : WeierstrassCurve M)
    (model : W.baseChange M = E₁)
    (ψ : F →ₐ[K] M) (N : ℕ) (a : G → Bool → F)
    (g : G →+ Point (W.baseChange M)) (inj : Function.Injective g)
    (raw : ∀ P, N • P = 0 →
      ψ (a P false) = affineCoords _ (g P) false ∧
      ψ (a P true) = affineCoords _ (g P) true) :
    ∃ r : G →+ E₁.toAffine.Point, Function.Injective r ∧
      ∀ P, N • P = 0 →
        ψ (a P false) = affineCoords _ (r P) false ∧
        ψ (a P true) = affineCoords _ (r P) true ∧
        ψ (a P false + algebraMap K F W.b₂ / 12) = affineCoords _ (r P) false + E₁.b₂ / 12 ∧
        ψ (2 * a P true + algebraMap K F W.a₁ * a P false + algebraMap K F W.a₃) =
          2 * affineCoords _ (r P) true + E₁.a₁ * affineCoords _ (r P) false + E₁.a₃ := by
  subst E₁
  refine ⟨g, inj, ?_⟩
  intro P hP
  obtain ⟨hx, hy⟩ := raw P hP
  refine ⟨hx, hy, ?_, ?_⟩
  · rw [map_add, map_div₀, map_ofNat, ψ.commutes, hx]
    exact congrArg (fun z => affineCoords _ (g P) false + z / 12)
      (WeierstrassCurve.map_b₂ W (algebraMap K M)).symm
  · simp only [map_add, map_mul, map_ofNat, ψ.commutes, hx, hy]
    rfl

#print axioms descendThreeInjectionN7
end Q484.CrystalFull
