import Q484.JointCrystal.Entry75FromShort
namespace Q484.JointCrystal
open Q484.HeightFull WeierstrassCurve.Affine
set_option maxHeartbeats 1500000

theorem entry75ShortIdem {F : Type} [Field F] [CharZero F] (g₂ g₃ : F) :
    (markedShort g₂ g₃).c₄/12 = g₂ ∧ (markedShort g₂ g₃).c₆/216 = g₃ ∧
    markedShort ((markedShort g₂ g₃).c₄/12) ((markedShort g₂ g₃).c₆/216) =
      markedShort g₂ g₃ := by
  have h₄ : (markedShort g₂ g₃).c₄/12 = g₂ := by
    simp only [markedShort,WeierstrassCurve.c₄,WeierstrassCurve.b₂,WeierstrassCurve.b₄]
    ring
  have h₆ : (markedShort g₂ g₃).c₆/216 = g₃ := by
    simp only [markedShort,WeierstrassCurve.c₆,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆]
    ring
  exact ⟨h₄,h₆,by rw [h₄,h₆]⟩

private theorem shortSomeEq {D S : WeierstrassCurve.Affine ℂ}
    {u v x y : ℂ} (h : D.Nonsingular u v) (k : S.Nonsingular x y)
    (e : D = S) (hx : u = x) (hy : v = y) :
    HEq (Point.some u v h) (Point.some x y k) := by
  subst D u v
  rfl

theorem entry75ShortEquivIdem (g₂ g₃ : ℂ) [(markedShort g₂ g₃).IsElliptic]
    (P : (markedShort g₂ g₃).Point) :
    HEq (entry75ShortEquiv (markedShort g₂ g₃) P) P := by
  have eq := (entry75ShortIdem g₂ g₃).2.2
  cases P with
  | zero =>
    suffices ∀ D S : WeierstrassCurve.Affine ℂ, D = S →
        HEq (Point.zero : D.Point) (Point.zero : S.Point) from this _ _ eq
    rintro D S rfl
    rfl
  | some x y h =>
    apply shortSomeEq _ h eq
    · simp [markedShort,WeierstrassCurve.b₂]
    · simp [markedShort]

#print axioms entry75ShortIdem
#print axioms entry75ShortEquivIdem
end Q484.JointCrystal
