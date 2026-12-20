import Q484.CrystalFull.TransportAvoidKernelMatrix
import Q484.CrystalFull.TransportTwoRows
namespace Q484.Crystal
open Q484.CrystalFull WeierstrassCurve
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
set_option maxHeartbeats 3600000

theorem transport_vertical_model (E : WeierstrassCurve F) [E.IsElliptic] (c : F)
    (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool F)
    (ga : represents E T a) (Q : Matrix (Fin 2) (Fin 2) F) (act : LiftShortAction E a Q) :
    let Y := transportVertical c • E
    ∃ (e : E.toAffine.Point ≃+ Y.toAffine.Point)
      (b : AddMonoid.End Y.toAffine.Point) (U : Bool × Bool → MvPolynomial Bool F),
      (∀ P, P ≠ 0 → affineCoords Y.toAffine (e P) true = affineCoords E.toAffine P true - c) ∧
      (∀ P, e (a P) = b (e P)) ∧ represents Y U b ∧ LiftShortAction Y b Q ∧
      ∃ (_ : DecidableEq E.toAffine.FunctionField) (A : TraceAtlas E.toAffine)
        (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
        (_ : DecidableEq Y.toAffine.FunctionField) (B : TraceAtlas Y.toAffine)
        (v : Y.toAffine.FunctionField →ₐ[F] Y.toAffine.FunctionField),
        tracePullEval A a u ∧ tracePullEval B b v ∧
        ∀ p q : F × F, transportGenericPull E.toAffine E.toAffine u p q ↔
          transportGenericPull Y.toAffine Y.toAffine v p q := by
  classical
  intro Y
  obtain ⟨inst,A,u,G,hu,hG,hQ⟩ := act
  obtain ⟨B⟩ := trace_atlas Y.toAffine
  obtain ⟨e,f,b,U,v,H,h,_,comm,gb,_,_,hv,_,hH,eq⟩ :=
    transport_vertical_graph_matrix E c A B a T ga u hu G hG
  have he : Y.b₂ = E.b₂ := by simp [Y,transportVertical,b₂,variableChange_def]
  refine ⟨e,b,U,fun P hp => (h P hp).2,comm,gb,⟨inferInstance,B,v,H,hv,hH,?_⟩,
    inst,A,u,inferInstance,B,v,hu,hv,?_⟩
  · rw [he,eq,hQ]
  intro p q
  let g := (traceTransportBasis E.toAffine).equiv.symm.toLinearMap.comp
    (G.comp (traceTransportBasis E.toAffine).equiv.toLinearMap)
  let j := (traceTransportBasis Y.toAffine).equiv.symm.toLinearMap.comp
    (H.comp (traceTransportBasis Y.toAffine).equiv.toLinearMap)
  have ge : j = g := by
    have h₁ : j (1,0) = g (1,0) := Prod.ext (congrArg (fun M => M 0 0) eq) (congrArg (fun M => M 0 1) eq)
    have h₂ : j (0,1) = g (0,1) := Prod.ext (congrArg (fun M => M 1 0) eq) (congrArg (fun M => M 1 1) eq)
    apply LinearMap.ext
    intro x
    rw [show x = x.1 • ((1,0):F × F) + x.2 • ((0,1):F × F) by simp,
      map_add,map_add,map_smul,map_smul,map_smul,map_smul,h₁,h₂]
  have hj : transportGenericPull Y.toAffine Y.toAffine v p (j p) := hH p
  rw [ge] at hj
  have hg : transportGenericPull E.toAffine E.toAffine u p (g p) := hG p
  constructor
  · intro hq
    rw [transport_generic_pull_unique _ _ _ hq hg]
    exact hj
  · intro hq
    rw [transport_generic_pull_unique _ _ _ hq hj]
    exact hg

#print axioms transport_vertical_model
end Q484.Crystal
