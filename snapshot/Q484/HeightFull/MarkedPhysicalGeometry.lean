import Q484.HeightFull.MarkedRecover
namespace Q484.HeightFull
open WeierstrassCurve.Affine Q484.Height.MarkedProjection Q484.Height.SigmaPeriods
open scoped Classical
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {F L I : Type} [Field L] [Field F] [Algebra L F] [CharZero F] {K : I → Type}
    (g₂ g₃ : L)
local notation "ShortModel" => (markedShort g₂ g₃)

theorem markedPhysicalGeometry (m N : ℕ) (Q : I → Point ((markedShort g₂ g₃).baseChange F))
    (P : ∀ i, K i → Point ((markedShort g₂ g₃).baseChange F)) (B : I → F) (c : ∀ i, K i → F)
    (u t : ∀ i, K i → L)
    (good : Good Q P) (hn : ∀ i j, (2:ℕ) • P i j ≠ 0)
    (hu : ∀ i j, markedX (P i j) = algebraMap L F (u i j))
    (ht : ∀ i j, markedY (P i j) = algebraMap L F (t i j)) :
    let a := gridPhysical ShortModel m N Q P B c
    (∀ i, markedX (Q i) = a.W i) ∧
    (∀ i j, a.U i j = algebraMap L F (u i j)) ∧ ∃
    (h : ∀ i, (markedShort (algebraMap L F g₂) (algebraMap L F g₃)).Nonsingular
      (a.W i) (a.W' i/2))
    (k : ∀ i j, (markedShort (algebraMap L F g₂) (algebraMap L F g₃)).Nonsingular
      (algebraMap L F (u i j)) (algebraMap L F (t i j)/2)), (∀ i j, a.W i ≠ algebraMap L F (u i j)) ∧
      (∀ i j, (2:ℕ) • Point.some _ _ (k i j) ≠ 0) ∧
      (fun i j => markedX (Q i + P i j)) = (fun i j => markedX (Point.some _ _ (h i) + Point.some _ _ (k i j))) ∧
      (fun i j => markedX (Q i - P i j)) = (fun i j => markedX (Point.some _ _ (h i) - Point.some _ _ (k i j))) := by
  intro a
  have x (i : I) : markedX (Q i) = a.W i := by
    change _ = gridAffineX ShortModel (Q i)
    cases Q i <;> rfl
  have y (i : I) : markedY (Q i) = a.W' i := by
    change _ = gridAffineY ShortModel (Q i)
    cases Q i <;> rfl
  refine ⟨x,?_,markedRecoverRow (vectorGridShort (L:=F) g₂ g₃) Q P a.W a.W'
    (fun i j => algebraMap L F (u i j)) (fun i j => algebraMap L F (t i j)) good hn x y hu ht⟩
  intro i j
  change gridAffineX ShortModel (P i j) = _
  rw [← hu]
  cases P i j <;> rfl

#print axioms markedPhysicalGeometry
end Q484.HeightFull
