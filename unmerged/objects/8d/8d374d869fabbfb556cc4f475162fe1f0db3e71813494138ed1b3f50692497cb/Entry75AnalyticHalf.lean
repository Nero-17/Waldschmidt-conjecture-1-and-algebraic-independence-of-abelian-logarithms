import Q484.JointCrystal.Entry75PeriodZeta
import Q484.JointCrystal.Entry75HalfLegendre
import Q484.JointCrystal.Entry75LegendreCorners
import Q484.JointCrystal.Entry75PeriodBox
import Q484.JointCrystal.Entry75ZetaRegular
import Q484.JointCrystal.Entry75BothEdges
namespace Q484.JointCrystal
open Q484.Crystal
set_option maxHeartbeats 1500000

theorem entry75AnalyticHalf {C : Type} [AddCommGroup C]
    (exp : ℂ →+ C) (Λ : ℤ × ℤ →+ ℂ) (inj : Function.Injective Λ)
    (exactness : ∀ z, exp z = 0 ↔ z ∈ Set.range Λ)
    (L : PeriodPair) (periods : Set.range Λ = (L.lattice : Set ℂ))
    (orient : 0 < (Λ (1,0) / Λ (0,1)).im) :
    tracePeriodZeta L (Λ (0,1) / 2) * (Λ (1,0) / 2) -
      tracePeriodZeta L (Λ (1,0) / 2) * (Λ (0,1) / 2) =
        Real.pi * Complex.I / 2 := by
  obtain ⟨f,hf,hd⟩ := entry75ZetaRegular L
  have avoid (z : ℂ) (hz : z ∈ entry75PeriodBox (Λ (1,0)) (Λ (0,1))) (hn : z ≠ 0) :
      z ∉ L.lattice := by
    intro h
    apply hn
    apply entry75BoxUnique Λ orient z hz
    rw [periods]
    exact h
  obtain ⟨H,hH⟩ := entry75PeriodPrimitive (Λ (1,0)) (Λ (0,1)) orient f
    (fun z hz => (hd z (or_iff_not_imp_left.mpr (avoid z hz))).differentiableWithinAt)
  obtain ⟨η,_,shift,_⟩ := entry75PeriodZeta exp Λ exactness L periods
  have hshift (z : ℂ) (hz : z ∈ entry75PeriodBox (Λ (1,0)) (Λ (0,1))) (hn : z ≠ 0) :
      exp z ≠ 0 := fun h => hn (entry75BoxUnique Λ orient z hz ((exactness z).mp h))
  obtain ⟨ha,hb⟩ := entry75BothEdges (Λ (1,0)) (Λ (0,1)) (η (1,0)) (η (0,1))
    H (tracePeriodZeta L) orient
    (fun z hz hn => by rw [← hf z (avoid z hz hn)]; exact hH z hz)
    (fun z hz hn => shift z (hshift z hz hn) (1,0))
    (fun z hz hn => shift z (hshift z hz hn) (0,1))
  have h := entry75LegendreCorners _ _ _ _ H orient ha hb
  have hh := entry75HalfShift exp Λ η inj exactness (tracePeriodZeta L) (trace_period_zeta_neg L) shift
  rw [hh (1,0) (by intro y e; have h := congrArg Prod.fst e; change y.1+y.1=1 at h; omega),
      hh (0,1) (by intro y e; have h := congrArg Prod.snd e; change y.2+y.2=1 at h; omega)] at h
  linear_combination -h / 4

#print axioms entry75AnalyticHalf
end Q484.JointCrystal
