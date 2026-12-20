import Q484.MixedSlots.ThreeGridDescentN6
import Q484.MixedSlots.ThreeGridPlaceMapN7
namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.MixedSlots Q484.Crystal WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
theorem threeGridPlaceDescentN7 {K L M ι : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    [Algebra L ℂ] [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L] [Normal K M]
    [IsGalois M L] {N d : ℕ} [NeZero N] {E : ι → WeierstrassCurve.Affine K}
    (betti : ∀ i, CurveBetti (E i) L) (slot : ι → Fin 2 ↪ Fin d)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (hU : ∀ (g : L ≃ₐ[K] L) i, (U (g.restrictNormal M)).val.submatrix (slot i) (slot i) =
      (betti i).finiteMatrix N (NeZero.ne N) g) :
    ∃ a : ∀ i, Point ((E i).baseChange L) → Bool → M,
      (∀ i P, N • P = 0 → ∀ b, algebraMap M L (a i P b) = affineCoords _ P b) ∧
      (∀ i T, N • T = 0 → T ≠ 0 → ∀ P, N • P = 0 → P ≠ 0 → P ≠ T → P ≠ -T →
        a i P false ≠ a i T false) ∧
      ∀ (H : Type) [Field H] [Algebra K H] [DecidableEq H]
        (j : L →ₐ[K] H) (ψ : M →ₐ[K] H),
        (∀ c, j (algebraMap M L c) = ψ c) →
        ∀ i, ∃ g : Point ((E i).baseChange L) →+ Point ((E i).baseChange H),
          Function.Injective g ∧ ∀ P, N • P = 0 →
          ψ (a i P false) = affineCoords _ (g P) false ∧
          ψ (a i P true) = affineCoords _ (g P) true := by
  obtain ⟨a,ha⟩ := threeGridDescentN6 betti slot U hU
  refine ⟨a,ha,?_,?_⟩
  · intro i T ht nt P hp np ne nn eq
    have se := trace_slope_coordinate ((E i).baseChange L) T P nt np ne nn
    apply se.symm
    rw [← ha i P hp,← ha i T ht,eq]
  · intro H _ _ _ j ψ compat i
    exact threeGridPlaceMapN7 (E i) j (algebraMap M L) ψ.toRingHom compat N (a i) (ha i)

#print axioms threeGridPlaceDescentN7
end Q484.ChartPhysical
