import Q484.CrystalFull.TransportGraphDet
import Q484.Crystal.TraceFinitePull
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
variable {k : Type*} [Field k] [CharZero k] [DecidableEq k]
set_option maxHeartbeats 2400000

theorem lift_short_action_det (E : WeierstrassCurve k) [E.IsElliptic]
    {a : AddMonoid.End E.toAffine.Point} {P : Matrix (Fin 2) (Fin 2) k}
    (h : LiftShortAction E a P)
    (exactPull : ∀ u : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField,
      (letI := u.toRingHom.toAlgebra
       @Module.Finite E.toAffine.FunctionField E.toAffine.FunctionField _ _ u.toRingHom.toAlgebra.toModule) →
      ∀ ω x, pdPull u ω = D k E.toAffine.FunctionField x → ∃ y, ω = D k E.toAffine.FunctionField y) :
    P.det ≠ 0 := by
  obtain ⟨inst,A,u,G,_,act,rfl⟩ := h
  rw [Matrix.det_mul, Matrix.det_mul,trace_gauge_det,trace_gauge_det,one_mul,mul_one]
  exact transport_graph_det_of_descent E u G act (exactPull u (trace_finite_pull _ _ u))

theorem lift_short_gl (M : IntermediateField ℚ k) (P : Matrix (Fin 2) (Fin 2) k)
    (h : ∀ i j, P i j ∈ M) (hd : P.det ≠ 0) :
    ∃ Q : (Matrix (Fin 2) (Fin 2) M)ˣ, (Q.val.map M.val) = P := by
  let A : Matrix (Fin 2) (Fin 2) M := Matrix.of fun i j => ⟨P i j,h i j⟩
  have he : A.map M.val = P := by ext; rfl
  have ha : A.det ≠ 0 := by
    intro hz
    apply hd
    rw [← he,Matrix.det_fin_two] 
    rw [Matrix.det_fin_two] at hz
    exact congrArg M.val hz
  obtain ⟨Q,hQ⟩ := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr ha)
  exact ⟨Q,by rw [hQ,he]⟩
#print axioms lift_short_gl
end Q484.CrystalFull

