import Q484.CrystalFull.LiftShortGL

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull KaehlerDifferential
variable {k : Type*} [Field k] [CharZero k] [DecidableEq k]
set_option maxHeartbeats 2000000
local notation "M₂" => Matrix (Fin 2) (Fin 2)

def Entry75PullDiff (E : WeierstrassCurve k) [E.IsElliptic] (a : AddMonoid.End E.toAffine.Point) : Prop :=
  ∀ [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (u : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField), tracePullEval A a u →
    ∀ n : ℤ, ∃ v : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField,
    ∀ p : k × k, ∃ x, pdPull v (transportGenericForm E.toAffine p) -
      (pdPull u (transportGenericForm E.toAffine p) - n • transportGenericForm E.toAffine p) =
        D k E.toAffine.FunctionField x

private theorem diffMat75 (E : WeierstrassCurve k) [E.IsElliptic]
    (G : Module.End k (transportH1 E)) (n : ℤ) :
    transportCohomMatrix E E (G - n • LinearMap.id) =
      transportCohomMatrix E E G - (n : M₂ k) := by
  rw [← zsmul_one n, ← Int.cast_smul_eq_zsmul k n]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transportCohomMatrix, traceTransportRowMatrix, Matrix.one_apply, ← Int.cast_smul_eq_zsmul k]

theorem entry75Difference (E : WeierstrassCurve k) [E.IsElliptic]
    {a : AddMonoid.End E.toAffine.Point} {P : M₂ k}
    (h : LiftShortAction E a P) (diff : Entry75PullDiff E a)
    (exactPull : ∀ u : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField,
      (letI := u.toRingHom.toAlgebra
       @Module.Finite E.toAffine.FunctionField E.toAffine.FunctionField _ _ u.toRingHom.toAlgebra.toModule) →
      ∀ ω x, pdPull u ω = D k E.toAffine.FunctionField x → ∃ y, ω = D k E.toAffine.FunctionField y) :
    ∀ n : ℤ, (P - (n : M₂ k)).det ≠ 0 := by
  obtain ⟨inst,A,u,G,eval,act,rfl⟩ := h
  intro n
  obtain ⟨v,hv⟩ := @diff inst A u eval n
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
  have hd := transport_graph_det_of_descent E v _ ha (exactPull v (trace_finite_pull _ _ v))
  rw [diffMat75] at hd
  have he (c : k) (T : M₂ k) : traceGauge (-c) * T * traceGauge c - (n : M₂ k) =
      traceGauge (-c) * (T - (n : M₂ k)) * traceGauge c := by
    rw [mul_sub,sub_mul,← zsmul_one n,mul_smul_comm,mul_one,smul_mul_assoc,trace_gauge_neg_mul]
  rw [he, Matrix.det_mul,Matrix.det_mul,trace_gauge_det,trace_gauge_det,one_mul,mul_one]
  exact hd

#print axioms entry75Difference
end Q484.JointCrystal
