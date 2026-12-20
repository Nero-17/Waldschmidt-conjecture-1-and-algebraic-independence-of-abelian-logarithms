import Q484.SignedFull.DirectPsiManyCoordPeriod

namespace Q484.Signed.Direct
open WeierstrassCurve
variable (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve ℚ)

theorem psiManyCoord_base_c4 :
    (E.baseChange K).c₄/12 = algebraMap ℚ K (E.c₄/12) := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map, c₄, b₂, b₄, b₆, map_div₀, map_ofNat]

theorem psiManyCoord_base_c6 :
    (E.baseChange K).c₆/216 = algebraMap ℚ K (E.c₆/216) := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map, c₆, b₂, b₄, b₆, map_div₀, map_ofNat]

theorem psiManyCoord_base_a1 (h : IsIntegral ℤ E.a₁) :
    IsIntegral ℤ (E.baseChange K).a₁ :=
  IsIntegral.map (algebraMap ℚ K).toIntAlgHom h

theorem psiManyCoord_base_a2 (h : IsIntegral ℤ E.a₂) :
    IsIntegral ℤ (E.baseChange K).a₂ :=
  IsIntegral.map (algebraMap ℚ K).toIntAlgHom h

theorem psiManyCoord_base_a3 (h : IsIntegral ℤ E.a₃) :
    IsIntegral ℤ (E.baseChange K).a₃ :=
  IsIntegral.map (algebraMap ℚ K).toIntAlgHom h

theorem psiManyCoord_base_a4 (h : IsIntegral ℤ E.a₄) :
    IsIntegral ℤ (E.baseChange K).a₄ :=
  IsIntegral.map (algebraMap ℚ K).toIntAlgHom h

theorem psiManyCoord_base_a6 (h : IsIntegral ℤ E.a₆) :
    IsIntegral ℤ (E.baseChange K).a₆ :=
  IsIntegral.map (algebraMap ℚ K).toIntAlgHom h

#print axioms psiManyCoord_base_c4
#print axioms psiManyCoord_base_c6
#print axioms psiManyCoord_base_a1
#print axioms psiManyCoord_base_a2
#print axioms psiManyCoord_base_a3
#print axioms psiManyCoord_base_a4
#print axioms psiManyCoord_base_a6
end Q484.Signed.Direct
