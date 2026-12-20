import Q484.CrystalFull.LiftShortGL

namespace Q484.JointCrystal
open Q484.Crystal KaehlerDifferential
variable {k : Type*} [Field k] [CharZero k]
set_option maxHeartbeats 2000000

theorem entry75DifferenceDegree (E : WeierstrassCurve k) [E.IsElliptic]
    {u v : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField}
    {G : Module.End k (transportH1 E)} (act : transportCohomRealizes E E u G)
    (hv : ∀ p : k × k, ∃ x, pdPull v (transportGenericForm E.toAffine p) -
      (pdPull u (transportGenericForm E.toAffine p) - transportGenericForm E.toAffine p) =
        D k E.toAffine.FunctionField x) :
    transportCohomRealizes E E v (G - 1) ∧
      (transportCohomMatrix E E (G - 1)).det = (1 - transportCohomMatrix E E G).det := by
  constructor
  · intro p
    obtain ⟨x,hx⟩ := hv p
    obtain ⟨y,hy⟩ := act p
    refine ⟨x+y,?_⟩
    rw [map_add, ← hx, ← hy]
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearEquiv.symm_apply_apply]
    unfold transportGenericForm
    simp only [map_sub, Submodule.coe_sub, Prod.fst_sub]
    abel
  · have mat : transportCohomMatrix E E (G - 1) = transportCohomMatrix E E G - 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [transportCohomMatrix, traceTransportRowMatrix, Matrix.one_apply]
    rw [mat, ← neg_sub (1 : Matrix (Fin 2) (Fin 2) k) (transportCohomMatrix E E G)]
    simp [Matrix.det_fin_two]

#print axioms entry75DifferenceDegree
end Q484.JointCrystal
