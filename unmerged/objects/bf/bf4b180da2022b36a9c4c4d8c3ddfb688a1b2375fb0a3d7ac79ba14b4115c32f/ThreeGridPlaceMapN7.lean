import Q484.MixedSlots.ThreeGridBetaRead
namespace Q484.ChartPhysical
open Q484.Crystal WeierstrassCurve.Affine
variable {K L M F : Type} [Field K] [Field L] [Field M] [Field F]
  [Algebra K L] [Algebra K M] [DecidableEq L] [DecidableEq M]

theorem threeGridPlaceMapN7 (W : WeierstrassCurve.Affine K) (j : L →ₐ[K] M)
    (ι : F →+* L) (ψ : F →+* M) (compat : ∀ a, j (ι a) = ψ a)
    (N : ℕ) (a : Point (W.baseChange L) → Bool → F)
    (ha : ∀ P, N • P = 0 → ∀ b, ι (a P b) = affineCoords _ P b) :
    ∃ g : Point (W.baseChange L) →+ Point (W.baseChange M), Function.Injective g ∧
      ∀ P, N • P = 0 →
        ψ (a P false) = affineCoords _ (g P) false ∧
        ψ (a P true) = affineCoords _ (g P) true := by
  let g := Point.map (W' := W) j
  refine ⟨g,Point.map_injective (W' := W) j,?_⟩
  intro P hp
  have eq (b : Bool) : ψ (a P b) = affineCoords _ (g P) b := by
    rw [← compat,ha P hp]
    cases P with
    | zero => change j 0 = 0; rw [map_zero]
    | some x y h => cases b <;> rfl
  exact ⟨eq false,eq true⟩

#print axioms threeGridPlaceMapN7
end Q484.ChartPhysical
