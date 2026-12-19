import Q484.JointCrystal.Entry75EdgeSlit
import Q484.JointCrystal.Entry75LegendreEdge
import Q484.JointCrystal.Entry75PeriodBox

namespace Q484.JointCrystal

theorem entry75BothEdges (a b η θ : ℂ) (H ζ : ℂ → ℂ) (orient : 0 < (a/b).im)
    (der : ∀ z ∈ entry75PeriodBox a b, z ≠ 0 → HasDerivAt H (ζ z - z⁻¹) z)
    (ha : ∀ z ∈ entry75PeriodBox a b, z ≠ 0 → ζ (z+a) = ζ z + η)
    (hb : ∀ z ∈ entry75PeriodBox a b, z ≠ 0 → ζ (z+b) = ζ z + θ) :
    entry75EdgeExpr a b η H (1/2) = entry75EdgeExpr a b η H (-1/2) ∧
    entry75EdgeExpr b a θ H (1/2) = entry75EdgeExpr b a θ H (-1/2) := by
  constructor
  · apply entry75LegendreEdge
    intro t ht
    let z := -a/2 + t*b
    have ht' : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h₁ : z ∈ entry75PeriodBox a b :=
      ⟨-1/2, t, by norm_num, ht', by unfold z; push_cast; ring⟩
    have h₂ : z+a ∈ entry75PeriodBox a b :=
      ⟨1/2, t, by norm_num, ht', by unfold z; push_cast; ring⟩
    obtain ⟨hz, hu, hs⟩ := entry75EdgeSlit a b orient.ne' t
    refine ⟨hz, hu, hs, ζ z, der z h₁ hz, ?_⟩
    rw [← ha z h₁ hz]
    exact der (z+a) h₂ hu
  · apply entry75LegendreEdge
    intro t ht
    let z := -b/2 + t*a
    have ht' : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h₁ : z ∈ entry75PeriodBox a b :=
      ⟨t, -1/2, ht', by norm_num, by unfold z; push_cast; ring⟩
    have h₂ : z+b ∈ entry75PeriodBox a b :=
      ⟨t, 1/2, ht', by norm_num, by unfold z; push_cast; ring⟩
    obtain ⟨hz, hu, hs⟩ := entry75EdgeSlit b a (entry75EdgeSwap a b orient.ne') t
    refine ⟨hz, hu, hs, ζ z, der z h₁ hz, ?_⟩
    rw [← hb z h₁ hz]
    exact der (z+b) h₂ hu

#print axioms entry75BothEdges
end Q484.JointCrystal
