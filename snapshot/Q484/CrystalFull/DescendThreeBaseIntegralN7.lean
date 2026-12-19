import Mathlib

namespace Q484.CrystalFull

theorem descendThreeBaseIntegralN7 {F ι : Type*} [Field F] [NumberField F]
    (W : ι → WeierstrassCurve F)
    (hw : ∀ i, IsIntegral ℤ (W i).a₁ ∧ IsIntegral ℤ (W i).a₂ ∧
      IsIntegral ℤ (W i).a₃ ∧ IsIntegral ℤ (W i).a₄ ∧ IsIntegral ℤ (W i).a₆)
    (K : Type*) [Field K] [NumberField K] [Algebra F K] :
    ∀ i, IsIntegral ℤ ((W i).baseChange K).a₁ ∧ IsIntegral ℤ ((W i).baseChange K).a₂ ∧
      IsIntegral ℤ ((W i).baseChange K).a₃ ∧ IsIntegral ℤ ((W i).baseChange K).a₄ ∧
      IsIntegral ℤ ((W i).baseChange K).a₆ := by
  intro i
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := hw i
  exact ⟨IsIntegral.map (IsScalarTower.toAlgHom ℤ F K) h₁,
    IsIntegral.map (IsScalarTower.toAlgHom ℤ F K) h₂,
    IsIntegral.map (IsScalarTower.toAlgHom ℤ F K) h₃,
    IsIntegral.map (IsScalarTower.toAlgHom ℤ F K) h₄,
    IsIntegral.map (IsScalarTower.toAlgHom ℤ F K) h₆⟩

#print axioms descendThreeBaseIntegralN7
end Q484.CrystalFull
