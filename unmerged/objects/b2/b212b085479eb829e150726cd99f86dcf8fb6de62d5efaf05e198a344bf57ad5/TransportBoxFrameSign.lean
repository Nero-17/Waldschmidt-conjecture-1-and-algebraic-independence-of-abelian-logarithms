import Q484.HeightComplex.FactorModeBasis
namespace Q484.JointCrystal
open Matrix Q484.FourierCut Q484.Height.ComplexFactor
set_option maxHeartbeats 1400000
theorem transportBoxFrameSign {d : ℕ} (A T : Matrix (Fin d) (Fin d) ℂ) (s : Fin d → Bool)
    (hA : IsUnit A.det) (h : ∀ l, A *ᵥ symbolDirections T l = flipLabel s (Pi.single l 1)) :
    jetSymbol A = Matrix.diagonal (fun l => if s l then (-1 : ℂ) else 1) * T := by
  ext l j
  rw [Matrix.diagonal_mul]
  have haxis := jetSymbol_axis A hA l
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hA)
  have tau : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := tau_ne
  by_cases hl : s l = true
  · have hv : flipLabel s (Pi.single l (1:ℂ)) = -Pi.single l 1 := by
      funext k
      by_cases hk : k = l
      · subst k; simp [flipLabel,hl]
      · simp [flipLabel,Pi.single_apply,hk]
    have ht : symbolDirections (jetSymbol A) l = -symbolDirections T l := by
      apply hinj
      rw [haxis,Matrix.mulVec_neg,h,hv,neg_neg]
    have he := congrFun ht j
    simp only [symbolDirections,Pi.neg_apply] at he
    rw [if_pos hl,neg_one_mul]
    exact (div_left_inj' tau).mp (by rw [neg_div]; exact he)
  · have hv : flipLabel s (Pi.single l (1:ℂ)) = Pi.single l 1 := by
      funext k
      by_cases hk : k = l
      · subst k; simp [flipLabel,hl]
      · simp [flipLabel,Pi.single_apply,hk]
    have ht : symbolDirections (jetSymbol A) l = symbolDirections T l :=
      hinj (haxis.trans ((h l).trans hv).symm)
    rw [if_neg hl,one_mul]
    exact (div_left_inj' tau).mp (congrFun ht j)
#print axioms transportBoxFrameSign
end Q484.JointCrystal
