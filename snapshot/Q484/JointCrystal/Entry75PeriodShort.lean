import Q484.JointCrystal.Entry75Reference
import Q484.JointCrystal.Entry75PeriodBasis

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Module
variable {F : Type} [Field F] [CharZero F] (E : WeierstrassCurve F) [E.IsElliptic]

private theorem shortPairIndependent (c : F) :
    LinearIndependent F ![((1,0) : F × F), (-c,1)] := by
  refine linearIndependent_fin2.mpr ⟨?_,?_⟩
  · intro h
    exact one_ne_zero (congrArg Prod.snd h)
  · intro a h
    change a • ((-c,1) : F × F) = (1,0) at h
    have ha : a = 0 := by simpa using congrArg Prod.snd h
    rw [ha,zero_smul] at h
    exact zero_ne_one (congrArg Prod.fst h)

noncomputable def entry75PeriodShort : Basis (Fin 2) F (transportH1 E) :=
  (basisOfLinearIndependentOfCardEqFinrank (shortPairIndependent (E.b₂/12))
    (by simp [Module.finrank_prod])).map (traceTransportBasis E.toAffine).equiv

theorem entry75PeriodShort_zero :
    entry75PeriodShort E 0 = (traceTransportBasis E.toAffine).equiv (1,0) := by
  simp [entry75PeriodShort]

theorem entry75PeriodShort_one :
    entry75PeriodShort E 1 = (traceTransportBasis E.toAffine).equiv (-(E.b₂/12),1) := by
  simp [entry75PeriodShort]

theorem entry75PeriodShort_matrix (G : Module.End F (transportH1 E)) :
    (LinearMap.toMatrix (entry75PeriodShort E) (entry75PeriodShort E) G).transpose =
      traceGauge (-(E.b₂/12)) * transportCohomMatrix E E G * traceGauge (E.b₂/12) := by
  classical
  let A := traceGauge (-(E.b₂/12)) * transportCohomMatrix E E G * traceGauge (E.b₂/12)
  obtain ⟨h₀,h₁⟩ := shortRows75 (traceTransportBasis E.toAffine).equiv G (E.b₂/12) A rfl
  rw [← entry75PeriodShort_zero, ← entry75PeriodShort_one] at h₀ h₁
  change _ = A
  ext i j
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [h₀,h₁,Basis.repr_self,Finsupp.single_apply]

#print axioms entry75PeriodShort_matrix
end Q484.JointCrystal
