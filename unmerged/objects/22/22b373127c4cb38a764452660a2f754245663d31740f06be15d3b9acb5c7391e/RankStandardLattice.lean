import Q484.CrystalFull.JetModelInvariant
import Q484.Crystal.TracePeriodPair

namespace Q484.Height

theorem rankStandardDiscriminant (W : WeierstrassCurve.Affine ℤ) :
    ((W.c₄ : ℂ)/12)^3 - 27*((W.c₆ : ℂ)/216)^2 = (W.Δ : ℂ) := by
  have e : (W.c₄ : ℂ)^3 - (W.c₆ : ℂ)^2 = 1728*(W.Δ : ℂ) := by
    exact_mod_cast Q484.CrystalFull.jetModel_discriminant W
  linear_combination e / 1728

theorem rankStandardLattice (W : WeierstrassCurve.Affine ℤ) (hW : W.Δ ≠ 0)
    (lattice : ∀ g₂ g₃ : ℂ, g₂^3 - 27*g₃^2 ≠ 0 → ∃ L : PeriodPair, L.g₂ = g₂ ∧ L.g₃ = g₃) :
    ∃ L : PeriodPair, L.g₂ = (W.c₄ : ℂ)/12 ∧ L.g₃ = (W.c₆ : ℂ)/216 := by
  apply lattice
  rw [rankStandardDiscriminant]
  exact_mod_cast hW

#print axioms rankStandardLattice
end Q484.Height
