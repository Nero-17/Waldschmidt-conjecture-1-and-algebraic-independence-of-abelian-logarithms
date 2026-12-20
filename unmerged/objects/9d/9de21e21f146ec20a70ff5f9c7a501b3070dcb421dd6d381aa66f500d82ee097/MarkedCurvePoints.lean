import Q484.HeightFull.MarkedCurveEnvelope
namespace Q484.HeightFull
open Q484.Height.MarkedProjection WeierstrassCurve.Affine
variable {F I : Type} [Field F] [CharZero F] {K : I → Type}
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable def markedShort (g₂ g₃ : F) : WeierstrassCurve.Affine F :=
  ⟨0,0,0,-g₂/4,-g₃/4⟩

def markedX {E : WeierstrassCurve.Affine F} : E.Point → F
  | .zero => 0
  | .some x _ _ => x

theorem markedChord {g₂ g₃ x u y v : F}
    (h : (markedShort g₂ g₃).Nonsingular x y)
    (k : (markedShort g₂ g₃).Nonsingular u v) (hx : x ≠ u) :
    ((y-v)/(x-u))^2 = x + u + markedX (Point.some _ _ h + Point.some _ _ k) := by
  rw [Point.add_of_X_ne hx]
  simp only [markedX,addX,slope_of_X_ne hx,markedShort]
  ring

theorem MarkedCurveEquations.ofPoints (a : Values (F:=F) K) (g₂ g₃ : I → F)
    (t : ∀ i, K i → F)
    (h : ∀ i, (markedShort (g₂ i) (g₃ i)).Nonsingular (a.W i) (a.W' i/2))
    (k : ∀ i j, (markedShort (g₂ i) (g₃ i)).Nonsingular (a.U i j) (t i j/2))
    (hx : ∀ i j, a.W i ≠ a.U i j)
    (hn : ∀ i j, (2:ℕ) • Point.some _ _ (k i j) ≠ 0) :
    MarkedCurveEquations a g₂ g₃ t
      (fun i j => markedX (Point.some _ _ (h i) + Point.some _ _ (k i j)))
      (fun i j => markedX (Point.some _ _ (h i) - Point.some _ _ (k i j))) := by
  constructor
  · intro i
    have hh := (equation_iff _ _ _).mp (h i).1
    simp only [markedShort] at hh
    linear_combination 4 * hh
  · intro i j hz
    apply hn i j
    rw [two_nsmul]
    apply Point.add_self_of_Y_eq
    simp [negY,markedShort,hz]
  · intro i j
    rw [← markedChord (h i) (k i j) (hx i j)]
    ring
  · intro i j
    rw [sub_eq_add_neg (Point.some _ _ (h i)),Point.neg_some]
    rw [← markedChord (h i) (nonsingular_neg (k i j)) (hx i j)]
    simp only [negY,markedShort]
    ring
#print axioms MarkedCurveEquations.ofPoints
end Q484.HeightFull

