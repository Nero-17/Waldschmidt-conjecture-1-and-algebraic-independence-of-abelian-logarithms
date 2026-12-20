import Q484.CrystalFull.LiftShortGL

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull KaehlerDifferential
variable {k : Type*} [Field k] [CharZero k] [DecidableEq k]
set_option maxHeartbeats 2000000
local notation "M₂" => Matrix (Fin 2) (Fin 2)


theorem entry75ShiftMatrix (E : WeierstrassCurve k) [E.IsElliptic]
    (G : Module.End k (transportH1 E)) (n : ℤ) :
    transportCohomMatrix E E (G - n • LinearMap.id) =
      transportCohomMatrix E E G - (n : M₂ k) := by
  rw [← zsmul_one n, ← Int.cast_smul_eq_zsmul k n]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transportCohomMatrix, traceTransportRowMatrix, Matrix.one_apply, ← Int.cast_smul_eq_zsmul k]


theorem entry75ShiftRealize (E : WeierstrassCurve k) [E.IsElliptic]
    (u v : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField)
    (G : Module.End k (transportH1 E)) (n : ℤ)
    (act : transportCohomRealizes E E u G)
    (hv : ∀ p : k × k, ∃ x, pdPull v (transportGenericForm E.toAffine p) -
      (pdPull u (transportGenericForm E.toAffine p) - n • transportGenericForm E.toAffine p) =
        D k E.toAffine.FunctionField x) :
    transportCohomRealizes E E v (G - n • LinearMap.id) ∧
    transportCohomMatrix E E (G - n • LinearMap.id) =
      transportCohomMatrix E E G - (n : M₂ k) := by
  have ha : transportCohomRealizes E E v (G - n • LinearMap.id) := by
    intro p
    obtain ⟨x,hx⟩ := hv p
    obtain ⟨y,hy⟩ := act p
    refine ⟨x+y,?_⟩
    rw [map_add, ← hx, ← hy]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub,
      map_zsmul, LinearEquiv.symm_apply_apply]
    unfold transportGenericForm
    simp only [map_sub, map_zsmul, Submodule.coe_sub, Submodule.coe_smul_of_tower,
      Prod.fst_sub, Prod.smul_fst]
    abel

  exact ⟨ha,entry75ShiftMatrix E G n⟩

theorem entry75MatrixUnique (E : WeierstrassCurve k) [E.IsElliptic]
    {u : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField}
    {G H : Module.End k (transportH1 E)}
    (act : transportCohomRealizes E E u G) (act' : transportCohomRealizes E E u H) :
    transportCohomMatrix E E G = transportCohomMatrix E E H :=
  congrArg (transportCohomMatrix E E) (transport_cohom_unique E E act act')

#print axioms entry75ShiftMatrix
#print axioms entry75ShiftRealize
#print axioms entry75MatrixUnique
end Q484.JointCrystal
