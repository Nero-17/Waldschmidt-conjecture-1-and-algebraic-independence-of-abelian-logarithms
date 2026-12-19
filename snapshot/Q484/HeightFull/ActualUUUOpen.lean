import Q484.HeightFull.ActualUUU
import Q484.HeightFull.MarkedUnitPointSlope

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry WeierstrassCurve.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem actualUUUPoint {g₂ g₃ x y X Y : ℂ}
    [(markedShort g₂ g₃).IsElliptic]
    (p : (markedShort g₂ g₃).Nonsingular x y)
    (q : (markedShort g₂ g₃).Nonsingular X Y)
    (h : Point.some x y p + Point.some X Y q ≠ 0) :
    X-x ≠ 0 ∨ Y+y ≠ 0 := by
  by_cases e : X = x
  · right
    intro f
    apply h
    apply Point.add_of_Y_eq e.symm
    simp only [markedShort,negY]
    linear_combination f
  exact Or.inl (sub_ne_zero.mpr e)

theorem actualUUUOpen {L : Scheme.{0}} (x y X Y a b : Γ(L,⊤))
    (t : L) (ht : t ∈ L.basicOpen (X-x) ∨ t ∈ L.basicOpen (Y+y)) :
    ∃ (B : L.Opens), t ∈ B ∧ ∃ z : Γ(B.toScheme,⊤),
      ∀ (φ : Γ(B.toScheme,⊤) →+* ℂ),
      let ψ := φ.comp B.ι.appTop.hom
      (ψ y)^2 = (ψ x)^3 + ψ a * ψ x + ψ b →
      (ψ Y)^2 = (ψ X)^3 + ψ a * ψ X + ψ b →
      ψ X ≠ ψ x → φ z = -((ψ Y-ψ y)/(ψ X-ψ x)) := by
  have unit (s : Γ(L,⊤)) :
      IsUnit ((L.basicOpen s).ι.appTop s) := by
    let B := L.basicOpen s
    apply B.toScheme.toRingedSpace.isUnit_of_isUnit_germ ⊤ (B.ι.appTop s)
    intro u hu
    apply (B.toScheme.mem_basicOpen (B.ι.appTop s) u hu).mp
    erw [← Scheme.preimage_basicOpen_top B.ι s]
    exact u.property
  obtain ⟨B,hB,hd⟩ : ∃ B : L.Opens, t ∈ B ∧
      (IsUnit (B.ι.appTop X-B.ι.appTop x) ∨ IsUnit (B.ι.appTop Y+B.ι.appTop y)) := by
    rcases ht with h | h
    · exact ⟨_,h,.inl (by rw [← map_sub]; exact unit _)⟩
    · exact ⟨_,h,.inr (by rw [← map_add]; exact unit _)⟩
  exact ⟨B,hB,actualUUU _ _ _ _ (B.ι.appTop a) (B.ι.appTop b) hd⟩

#print axioms actualUUUOpen
#print axioms actualUUUPoint
end Q484.HeightFull
