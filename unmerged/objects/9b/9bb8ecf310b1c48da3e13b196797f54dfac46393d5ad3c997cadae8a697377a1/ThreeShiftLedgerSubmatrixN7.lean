import Q484.MixedSlots.ThreeGridProjectionN6
namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.Height Q484.JointCrystal Q484.Crystal.NeroFirstCopy

theorem threeShiftLedgerSubmatrixN7 {I J : Type} [Fintype I] [Fintype J] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    {K L M : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [Normal K M] [Normal K L] {N : ℕ} [NeZero N]
    {E : I × Fin 4 → WeierstrassCurve.Affine K} (c : ∀ a, CurveBetti (E a) L)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (hU : ∀ γ : L ≃ₐ[K] L, (U (γ.restrictNormal M)).val =
        physical w first (fun a => (c a).finiteMatrix N (NeZero.ne N) γ) e) :
    ∀ (γ : L ≃ₐ[K] L) a,
      (U (γ.restrictNormal M)).val.submatrix (threeGridSlotN6 e a) (threeGridSlotN6 e a) =
        (c (original w first a)).finiteMatrix N (NeZero.ne N) γ := by
  intro γ a
  ext i j
  let x := fun l : Fin d => if l = threeGridSlotN6 e a j then (1 : ZMod N) else 0
  have hx : (fun b => x (threeGridSlotN6 e a b)) =
      (fun b => if b = j then (1 : ZMod N) else 0) := by
    funext b
    simp [x]
  have h := threeGridProjectionN6 w first e c U hU γ a x i
  rw [hx] at h
  simpa [Matrix.mulVec, dotProduct, x, Matrix.submatrix_apply] using h

#print axioms threeShiftLedgerSubmatrixN7
end Q484.MixedSlots
