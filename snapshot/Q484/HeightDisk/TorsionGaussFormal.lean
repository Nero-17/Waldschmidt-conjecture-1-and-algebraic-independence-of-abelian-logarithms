import Q484.HeightDisk.TorsionGauss
import Q484.HeightDisk.SubgroupFree

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {F E G : Type} [NormedField F] [CharZero F] [IsUltrametricDist F]
  [CompleteSpace F] [AddCommGroup E] [AddCommGroup G]
set_option maxHeartbeats 2800000

theorem torsionGaussFormal (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (O : ValuationSubring F) (bound : ∀ z ∈ O, ‖z‖ ≤ 1)
    {a₁ a₂ a₃ a₄ a₆ : F}
    (h₁ : a₁ ∈ O) (h₂ : a₂ ∈ O) (h₃ : a₃ ∈ O) (h₄ : a₄ ∈ O) (h₆ : a₆ ∈ O)
    (π : E →+ G) (onto : Function.Surjective π) (b : E → F) (m : G → G → F)
    (law : ∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
      b (a+d) = b a + b d - (m (π a) (π d) + a₁/2))
    (axis : ∀ a d, π a = 0 ∨ π d = 0 ∨ π a + π d = 0 → b (a+d) = b a + b d)
    (x y : G → F)
    (eqn : ∀ a, a ≠ 0 → (y a)^2+a₁*x a*y a+a₃*y a=(x a)^3+a₂*(x a)^2+a₄*x a+a₆)
    (xneg : ∀ a, a ≠ 0 → x (-a) = x a)
    (chord : ∀ a d, a ≠ 0 → d ≠ 0 → x a ≠ x d → m a d*(x a-x d)=y a-y d)
    (sq : ∀ a d, a ≠ 0 → d ≠ 0 → a+d ≠ 0 → (m a d)^2+a₁*m a d=x a+x d+x (a+d)+a₂)
    (yneg : ∀ a, a ≠ 0 → y (-a) = -y a-a₁*x a-a₃)
    (H : AddSubgroup G) (outside : ∀ s, s ≠ 0 → s ∉ H → x s ∈ O)
    (t : G → F) (h0 : t 0 = 0) (hd : ∀ s ∈ H, ‖t s‖ < 1)
    (hz : ∀ s ∈ H, t s = 0 → s = 0)
    (hadd : ∀ s ∈ H, ∀ d ∈ H, ‖t (s+d) - (t s + t d)‖ ≤ ‖t s‖ * ‖t d‖) :
    let D : WeierstrassCurve F := ⟨a₁,a₂,a₃,a₄,a₆⟩
    let g₂ := 2 * (6 * (D.b₂ / 12)^2 - D.b₄)
    ∃ W T : PowerSeries F, LongWEquation D W ∧
      derivative (X*T) = PowerSeries.subst (X*T) (longField D W) ∧
      ∀ N : ℕ, ¬ p ∣ N → 
      ∀ a : E, N • a = 0 → π a ≠ 0 →
      ∃ U V B : ℕ → F, HJet U V B g₂ ∧ U 0 = x (π a) + D.b₂/12 ∧
        V 0 = 2*y (π a) + a₁*x (π a) + a₃ ∧ B 0 = b a ∧
        ∀ u v : F, ‖u‖ ≤ ((p:ℝ)^6)⁻¹ → ‖v‖ ≤ ((p:ℝ)^6)⁻¹ →
        let S := scalarSeries (longX W⁻¹ T D.b₂) *
          hExpSeries (hJetKernel (jetShift U u) (jetShiftB B u v 0))
        UnitBound ((p:ℝ)^5) S ∧ UnitBound ((p:ℝ)^5) S⁻¹ ∧
        (∀ n : ℕ, ‖coeff n S‖ * (((p:ℝ)^6)⁻¹)^n ≤ ((p:ℝ)⁻¹)^n ∧
          ‖coeff n S⁻¹‖ * (((p:ℝ)^6)⁻¹)^n ≤ ((p:ℝ)⁻¹)^n) ∧
        ∀ q : F, ‖q‖ ≤ ((p:ℝ)^6)⁻¹ → hValue S q * hValue S⁻¹ q = 1 := by
  intro D g₂
  obtain ⟨W,T,hw,hflow,h⟩ := torsionGauss p O bound h₁ h₂ h₃ h₄ h₆ π onto b m
    law axis x y eqn xneg chord sq yneg H outside
  exact ⟨W,T,hw,hflow,fun N hN => h N hN (formalSubgroup_free p H t h0 hd hz hadd hN)⟩

#print axioms torsionGaussFormal
end Q484.HeightDisk
