import Q484.MixedSlots.ThreeGridProjectionN6
namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.Height Q484.JointCrystal Q484.Crystal.NeroFirstCopy

theorem threeShiftLedgerOffN7 {I J : Type} [Fintype I] [Fintype J] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    {K L M : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [Normal K M] [Normal K L] {N : ℕ} [NeZero N]
    {E : I × Fin 4 → WeierstrassCurve.Affine K} (c : ∀ a, CurveBetti (E a) L)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (hU : ∀ γ : L ≃ₐ[K] L, (U (γ.restrictNormal M)).val =
        physical w first (fun a => (c a).finiteMatrix N (NeZero.ne N) γ) e) :
    ∀ γ a i j, j ∉ Set.range (threeGridSlotN6 e a) →
      (U γ).val (threeGridSlotN6 e a i) j = 0 := by
  intro γ a i j hj
  obtain ⟨σ,rfl⟩ := AlgEquiv.restrictNormalHom_surjective L γ
  let x := fun l : Fin d => if l = j then (1 : ZMod N) else 0
  have hx : (fun b => x (threeGridSlotN6 e a b)) = (0 : Fin 2 → ZMod N) := by
    funext b
    exact ite_eq_right (fun h => hj ⟨b,h⟩)
  have h := threeGridProjectionN6 w first e c U hU σ a x i
  rw [hx, Matrix.mulVec_zero] at h
  change (U (σ.restrictNormal M)).val (threeGridSlotN6 e a i) j = 0
  simpa [Matrix.mulVec, dotProduct, x] using h

#print axioms threeShiftLedgerOffN7
end Q484.MixedSlots
