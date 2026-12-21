import Q484.HeightDisk.WeierstrassFrame
import Q484.HeightDisk.ModelGauss
import Q484.HeightDisk.JetExists
import Q484.HeightDisk.TorsionNorm

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {F E G : Type} [NormedField F] [CharZero F] [IsUltrametricDist F]
  [CompleteSpace F] [AddCommGroup E] [AddCommGroup G]
set_option maxHeartbeats 2800000

theorem torsionGauss (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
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
    (H : AddSubgroup G) (outside : ∀ s, s ≠ 0 → s ∉ H → x s ∈ O) :
    let D : WeierstrassCurve F := ⟨a₁,a₂,a₃,a₄,a₆⟩
    let g₂ := 2 * (6 * (D.b₂ / 12)^2 - D.b₄)
    ∃ W T : PowerSeries F, LongWEquation D W ∧
      derivative (X*T) = PowerSeries.subst (X*T) (longField D W) ∧
      ∀ N : ℕ, ¬ p ∣ N → (∀ s ∈ H, N • s = 0 → s = 0) →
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
  obtain ⟨W,T,hw,_,hflow,_⟩ := weierstrassFrame p D
    (bound _ h₁) (bound _ h₂) (bound _ h₃) (bound _ h₄) (bound _ h₆)
  refine ⟨W,T,hw,hflow,?_⟩
  intro N hN free a ha np
  obtain ⟨hx,hy,hb⟩ := torsion_initial_norm p O bound h₁ h₂ h₃ h₄ h₆ π onto b m
    law axis x y eqn xneg chord sq yneg H hN free outside ha np
  obtain ⟨U,V,B,jet,hu,hv,hb0⟩ := jetExists (x (π a) + D.b₂/12)
    (2*y (π a) + a₁*x (π a) + a₃) (b a) g₂
  refine ⟨U,V,B,jet,hu,hv,hb0,?_⟩
  intro u v hu' hv'
  exact modelGauss p D W T (bound _ h₁) (bound _ h₂) (bound _ h₃) (bound _ h₄)
    (bound _ h₆) hw hflow jet (by rw [hu]; exact hx) (by rw [hv]; exact hy)
    (by rw [hb0]; exact hb) (by unfold g₂; ring) hu' hv'

#print axioms torsionGauss
end Q484.HeightDisk
