import Q484.CrystalFull.JetModelFive
import Q484.CrystalFull.TransportAvoidKernelInverse

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve
variable {R : Type*} [CommRing R]
set_option maxHeartbeats 1400000

noncomputable def jetModelVerticalSlope (c : R) (d : Fin 5 → R) : Fin 5 → R :=
  ![d 0,d 1,d 2,d 3 - c * d 0,d 4 - c * d 2]

theorem jetModelVerticalFive (H : WeierstrassCurve R) (c : R) (d : Fin 5 → R) :
    transportVertical (Polynomial.C c) • jetModelFive (jetModelCoeffs H) d =
      jetModelFive (jetModelCoeffs (transportVertical c • H)) (jetModelVerticalSlope c d) := by
  ext1 <;> simp [jetModelFive,jetModelCoeffs,jetModelVerticalSlope,transportVertical,
    variableChange_def, map_ofNat] <;> norm_num <;> ring

theorem jetModelVerticalDiff (H H' : WeierstrassCurve R) (c u : R) (d : Fin 5 → R)
    (h : ∀ i, jetModelCoeffs H' i - jetModelCoeffs H i = u * d i) :
    ∀ i, jetModelCoeffs (transportVertical c • H') i - jetModelCoeffs (transportVertical c • H) i =
      u * jetModelVerticalSlope c d i := by
  have h₀ : H'.a₁ - H.a₁ = u * d 0 := h 0
  have h₁ : H'.a₂ - H.a₂ = u * d 1 := h 1
  have h₂ : H'.a₃ - H.a₃ = u * d 2 := h 2
  have h₃ : H'.a₄ - H.a₄ = u * d 3 := h 3
  have h₄ : H'.a₆ - H.a₆ = u * d 4 := h 4
  intro i
  fin_cases i <;> simp [jetModelCoeffs,jetModelVerticalSlope,transportVertical,variableChange_def]
  · exact h₀
  · exact h₁
  · linear_combination h₂
  · linear_combination h₃ - c * h₀
  · linear_combination h₄ - c * h₂

theorem jetModelVerticalAdd (H H' : WeierstrassCurve R) (c u : R) (d : Fin 5 → R)
    (h : ∀ i, jetModelCoeffs H' i = jetModelCoeffs H i + u * d i) :
    ∀ i, jetModelCoeffs (transportVertical c • H') i =
      jetModelCoeffs (transportVertical c • H) i + u * jetModelVerticalSlope c d i := by
  intro i
  exact sub_eq_iff_eq_add'.mp (jetModelVerticalDiff H H' c u d
    (fun j => sub_eq_iff_eq_add'.mpr (h j)) i)

theorem jetModelVerticalInvariants (H : WeierstrassCurve R) (c : R) :
    (transportVertical c • H).c₄ = H.c₄ ∧ (transportVertical c • H).c₆ = H.c₆ ∧
      (transportVertical c • H).b₂ = H.b₂ := by
  refine ⟨?_,?_,?_⟩ <;> simp [transportVertical,variableChange_def,c₄,c₆,b₂,b₄,b₆] <;> ring

#print axioms jetModelVerticalAdd
#print axioms jetModelVerticalFive
#print axioms jetModelVerticalDiff
#print axioms jetModelVerticalInvariants
end Q484.CrystalFull
