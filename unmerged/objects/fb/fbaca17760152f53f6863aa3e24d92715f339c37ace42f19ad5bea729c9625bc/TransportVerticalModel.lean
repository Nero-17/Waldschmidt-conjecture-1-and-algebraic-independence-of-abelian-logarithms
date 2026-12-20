import Q484.CrystalFull.TransportAvoidKernelBase
import Q484.CrystalFull.TransportAvoidKernelLiftAvoid
namespace Q484.Crystal
open WeierstrassCurve
variable {R S : Type*} [CommRing R] [CommRing S]
set_option maxHeartbeats 1000000

theorem transport_vertical_coefficients (E : WeierstrassCurve R) (c : R) :
    let T := transportVertical c • E
    T.a₁ = E.a₁ ∧ T.a₂ = E.a₂ ∧ T.a₃ = E.a₃ + 2*c ∧
    T.a₄ = E.a₄ - E.a₁*c ∧ T.a₆ = E.a₆ - E.a₃*c - c^2 := by
  simp [transportVertical,variableChange_def] <;> ring_nf <;> simp

theorem transport_vertical_short (E : WeierstrassCurve R) (c : R) :
    let T := transportVertical c • E
    T.b₂ = E.b₂ ∧ T.c₄ = E.c₄ ∧ T.c₆ = E.c₆ ∧
    ∀ x y : R, 2*(y-c) + T.a₁*x + T.a₃ = 2*y + E.a₁*x + E.a₃ := by
  obtain ⟨e₁,e₂,e₃,e₄,e₆⟩ := transport_vertical_coefficients E c
  simp only [WeierstrassCurve.c₄,WeierstrassCurve.c₆,b₂,b₄,b₆,e₁,e₂,e₃,e₄,e₆]
  refine ⟨True.intro,?_,?_,fun x y => ?_⟩ <;> ring

theorem transport_vertical_parameters (E W : WeierstrassCurve R) (c : R) :
    let A := transportVertical c • E
    let B := transportVertical c • W
    B.a₁-A.a₁ = W.a₁-E.a₁ ∧ B.a₂-A.a₂ = W.a₂-E.a₂ ∧ B.a₃-A.a₃ = W.a₃-E.a₃ ∧
    B.a₄-A.a₄ = W.a₄-E.a₄-c*(W.a₁-E.a₁) ∧ B.a₆-A.a₆ = W.a₆-E.a₆-c*(W.a₃-E.a₃) := by
  obtain ⟨e₁,e₂,e₃,e₄,e₆⟩ := transport_vertical_coefficients E c
  obtain ⟨w₁,w₂,w₃,w₄,w₆⟩ := transport_vertical_coefficients W c
  simp only [e₁,e₂,e₃,e₄,e₆,w₁,w₂,w₃,w₄,w₆]
  refine ⟨True.intro,True.intro,?_,?_,?_⟩ <;> ring

theorem transport_vertical_pair (E W : WeierstrassCurve R) (c : R) (ρ : R →+* S)
    (h : E.map ρ = W.map ρ) :
    (transportVertical c • E).map ρ = (transportVertical c • W).map ρ ∧
    ∀ v : VariableChange R, transportVertical c • (v • E) =
      (transportVertical c * v) • E := by
  rw [transport_vertical_curve,transport_vertical_curve,h]
  exact ⟨rfl,fun v => (mul_smul _ _ _).symm⟩
#print axioms transport_vertical_short
#print axioms transport_vertical_parameters
#print axioms transport_vertical_pair
end Q484.Crystal

