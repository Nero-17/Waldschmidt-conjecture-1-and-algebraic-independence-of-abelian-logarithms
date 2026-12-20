import Q484.HeightFull.RankStandardParamRoot
import Q484.HeightFull.RankAnalyticLift

namespace Q484.Height
open Filter Topology WeierstrassCurve.Affine

local instance paramEqPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem rankParamPoint (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (A : bernardiFibre W p) :
    let t := -(bernardiActualX W p.val A / bernardiActualY W p.val A)
    let w := -(bernardiActualY W p.val A)⁻¹
    w = rankParamCubic (W.map (Int.castRingHom ℚ_[p.val])) t w := by
  cases A with
  | zero => simp [bernardiActualY, bernardiActualX, rankParamCubic]
  | some x y h =>
    change -y⁻¹ = rankParamCubic _ (-(x/y)) (-y⁻¹)
    have he := h.1
    rw [equation_iff] at he
    by_cases ny : y = 0
    · simp [ny,rankParamCubic]
    unfold rankParamCubic
    field_simp
    linear_combination -he

theorem rankParamEquation (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [TopologicalSpace (bernardiFibre W p)]
    (u : ℚ_[p.val] → bernardiFibre W p) (w : ℚ_[p.val] → ℚ_[p.val])
    (param :
      let t := fun A => -(bernardiActualX W p.val A / bernardiActualY W p.val A)
      Tendsto u (𝓝 0) (𝓝 0) ∧ (∀ᶠ A in 𝓝 0, u (t A) = A) ∧
      (∀ᶠ z in 𝓝 0, t (u z) = z) ∧
      (∀ᶠ z in 𝓝 0, w z = -(bernardiActualY W p.val (u z))⁻¹) ∧
      AnalyticAt ℚ_[p.val] w 0 ∧ w 0 = 0)
    (_origin : BernardiOrigin W p.val) :
    ∀ᶠ t in 𝓝 0, w t = t^3 + (W.a₁ : ℚ_[p.val])*t*w t + (W.a₂ : ℚ_[p.val])*t^2*w t +
      (W.a₃ : ℚ_[p.val])*(w t)^2 + (W.a₄ : ℚ_[p.val])*t*(w t)^2 + (W.a₆ : ℚ_[p.val])*(w t)^3 := by
  filter_upwards [param.2.2.1,param.2.2.2.1] with t ht hw
  have h := rankParamPoint W p (u t)
  dsimp only at h
  rw [ht,← hw] at h
  exact h.trans (by simp only [rankParamCubic, WeierstrassCurve.Affine.map,
    WeierstrassCurve.map,Int.coe_castRingHom]; ring)
end Q484.Height
#print axioms Q484.Height.rankParamEquation
