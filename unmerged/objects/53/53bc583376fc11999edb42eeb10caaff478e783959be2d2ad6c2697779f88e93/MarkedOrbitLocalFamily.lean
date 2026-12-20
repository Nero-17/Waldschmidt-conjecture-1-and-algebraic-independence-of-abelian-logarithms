import Q484.HeightFull.MarkedOrbitLocalSubgroup
import Q484.HeightFull.MarkedOrbitLocalDeep
namespace Q484.Height
open Q484.HeightDisk PowerSeries
open scoped Classical

theorem markedOrbitLocalFamily (p : ℕ) [hp : Fact p.Prime]
    (E : WeierstrassCurve ℚ_[p]) [E.IsElliptic]
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1) :
    ∃ W T : PowerSeries ℚ_[p], LongWEquation E W ∧
      derivative (X*T) = PowerSeries.subst (X*T) (longField E W) ∧
      ∃ m : ℕ, 0 < m ∧ ∃ q : E.toAffine.Point → ℚ_[p],
      ∀ M : ℕ, m ∣ M → ∀ P : E.toAffine.Point,
      ‖q (M • P)‖ ≤ ((p:ℝ)^10)⁻¹ ∧ M • P = longGroupPoint E W T (q (M • P)) := by
  obtain ⟨W,T,hw,ht,H,e,he,m,hm,hP⟩ := markedOrbitLocalSubgroup p E h1 h2 h3 h4 h6
  exact ⟨W,T,hw,ht,p^4*m,Nat.mul_pos (pow_pos hp.out.pos _) hm,
    markedOrbitLocalDeep p E W T e he m hP⟩
#print axioms markedOrbitLocalFamily
end Q484.Height

