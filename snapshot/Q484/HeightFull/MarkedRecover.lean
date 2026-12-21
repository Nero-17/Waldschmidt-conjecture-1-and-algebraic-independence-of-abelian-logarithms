import Q484.HeightFull.MarkedDeletion
import Q484.HeightFull.MarkedUnitPointWindow
import Q484.HeightFull.VectorGridX
namespace Q484.HeightFull
open WeierstrassCurve.Affine Q484.Height.MarkedProjection Q484.Height.SigmaPeriods
open scoped Classical
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
variable {F I : Type} [Field F] [CharZero F] {K : I → Type}

theorem markedRecover {W : WeierstrassCurve.Affine F} (Q : W.Point) (h : Q ≠ 0)
    {x y : F} (hx : markedX Q = x) (hy : markedY Q = y) :
    ∃ hp : W.Nonsingular x (y/2), Point.some _ _ hp = Q := by
  subst x y
  cases Q with
  | zero => exact (h rfl).elim
  | some x y hp =>
    simp only [markedX,markedY,mul_div_cancel_left₀ _ (by norm_num : (2:F) ≠ 0)]
    exact ⟨hp,trivial⟩

theorem markedRecoverRow {W : WeierstrassCurve.Affine F} {g₂ g₃ : F}
    (hW : W = markedShort g₂ g₃)
    (Q : I → W.Point) (P : ∀ i, K i → W.Point)
    (x y : I → F) (u t : ∀ i, K i → F)
    (good : Good Q P) (hn : ∀ i j, (2:ℕ) • P i j ≠ 0)
    (hx : ∀ i, markedX (Q i) = x i) (hy : ∀ i, markedY (Q i) = y i)
    (hu : ∀ i j, markedX (P i j) = u i j) (ht : ∀ i j, markedY (P i j) = t i j) :
    ∃ (h : ∀ i, (markedShort g₂ g₃).Nonsingular (x i) (y i/2))
    (k : ∀ i j, (markedShort g₂ g₃).Nonsingular (u i j) (t i j/2)),
    (∀ i j, x i ≠ u i j) ∧ (∀ i j, (2:ℕ) • Point.some _ _ (k i j) ≠ 0) ∧
    (fun i j => markedX (Q i + P i j)) =
      (fun i j => markedX (Point.some _ _ (h i) + Point.some _ _ (k i j))) ∧
    (fun i j => markedX (Q i - P i j)) =
      (fun i j => markedX (Point.some _ _ (h i) - Point.some _ _ (k i j))) := by
  subst W
  have nz (i : I) (j : K i) : P i j ≠ 0 := fun hz => hn i j (by rw [hz,smul_zero])
  choose h he using fun i => markedRecover (Q i) (good i).1 (hx i) (hy i)
  choose k ke using fun i j => markedRecover (P i j) (nz i j) (hu i j) (ht i j)
  refine ⟨h,k,?_,?_,?_,?_⟩
  · intro i j
    rw [← hx,← hu]
    apply markedXDistinct _ _ (good i).1 (nz i j)
    · exact fun hz => ((good i).2 j).2 (eq_neg_of_add_eq_zero_left hz)
    · exact fun hz => ((good i).2 j).1 (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hz))
  · intro i j
    rw [ke]
    exact hn i j
  · funext i j
    rw [he,ke]
  · funext i j
    rw [he,ke]

#print axioms markedRecover
#print axioms markedRecoverRow
end Q484.HeightFull
