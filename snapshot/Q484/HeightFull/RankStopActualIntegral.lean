import Q484.HeightFull.RankStopWaveCast
import Q484.HeightComplex.RankShortField

namespace Q484.Height
open Q484.HeightFull

theorem rankStopActualIntegral (D : WeierstrassCurve.Affine ℤ) (hD : D.Δ ≠ 0)
    (L : Type) [Field L] [NumberField L] :
    let M := WeierstrassCurve.map D (Int.castRingHom L)
    let g₂ := algebraMap ℚ L ((D.c₄ : ℚ)/12)
    let g₃ := algebraMap ℚ L ((D.c₆ : ℚ)/216)
    M.IsElliptic ∧ (markedShort g₂ g₃).IsElliptic ∧
    IsIntegral ℤ M.a₁ ∧ IsIntegral ℤ M.a₂ ∧ IsIntegral ℤ M.a₃ ∧
    IsIntegral ℤ M.a₄ ∧ IsIntegral ℤ M.a₆ ∧ g₂ = M.c₄/12 ∧ g₃ = M.c₆/216 := by
  intro M g₂ g₃
  have integral (a : ℤ) : IsIntegral ℤ (Int.castRingHom L a) := by
    exact isIntegral_algebraMap (R:=ℤ) (A:=L) (x:=a)
  refine ⟨?_, rankShortField D hD L, integral D.a₁, integral D.a₂, integral D.a₃,
    integral D.a₄, integral D.a₆, rankStopWaveCast D L⟩
  constructor
  rw [isUnit_iff_ne_zero, WeierstrassCurve.map_Δ]
  simp only [Int.coe_castRingHom]
  exact_mod_cast hD

#print axioms rankStopActualIntegral
end Q484.Height
