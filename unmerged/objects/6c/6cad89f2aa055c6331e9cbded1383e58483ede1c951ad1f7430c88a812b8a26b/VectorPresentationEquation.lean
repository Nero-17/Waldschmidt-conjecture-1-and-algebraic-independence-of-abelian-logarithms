import Q484.JointCrystal.CurveComplexPresentation

namespace Q484.HeightFull
open Q484.JointCrystal WeierstrassCurve.Affine
set_option maxHeartbeats 650000

theorem vectorPresentationEquation {K L : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [Algebra K ℂ] [IsScalarTower K L ℂ]
    {W : WeierstrassCurve.Affine K} (d : CurvePresentation W L)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (p : PeriodPair) {X Y : ℂ → ℂ}
    (aff : ∀ z ∉ p.lattice, ∃ h, d.exp z = Point.some (X z) (Y z / 2) h) :
    ∀ z ∉ p.lattice, (Y z/2)^2 = X z^3 + algebraMap K ℂ W.a₄ * X z + algebraMap K ℂ W.a₆ := by
  intro z hz
  obtain ⟨h,_⟩ := aff z hz
  have eq := (equation_iff _ _).mp h.1
  simp only [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₁,h₂,h₃,map_zero,
    zero_mul,add_zero,← IsScalarTower.algebraMap_apply K L ℂ] at eq
  exact eq

#print axioms vectorPresentationEquation
end Q484.HeightFull
