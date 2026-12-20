import Q484.CrystalFull.TransportAvoidKernelInverse
import Q484.CrystalFull.TransportGraphMatrix

namespace Q484.Crystal
open Q484.CrystalFull WeierstrassCurve
variable {k : Type*} [Field k] [CharZero k] [DecidableEq k] [IsAlgClosed k] [Infinite k]
set_option maxHeartbeats 3500000

theorem transport_vertical_graph_matrix (E : WeierstrassCurve k) [E.IsElliptic] (c : k)
    [DecidableEq E.toAffine.FunctionField] [DecidableEq (transportVertical c • E).toAffine.FunctionField]
    (A : TraceAtlas E.toAffine) (B : TraceAtlas (transportVertical c • E).toAffine)
    (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool k)
    (ga : represents E T a) (u : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField)
    (hu : tracePullEval A a u) (G : Module.End k (transportH1 E))
    (hG : transportCohomRealizes E E u G) :
    let Y := transportVertical c • E
    ∃ (e : E.toAffine.Point ≃+ Y.toAffine.Point)
      (f : Y.toAffine.FunctionField ≃ₐ[k] E.toAffine.FunctionField)
      (b : AddMonoid.End Y.toAffine.Point) (U : Bool × Bool → MvPolynomial Bool k)
      (v : Y.toAffine.FunctionField →ₐ[k] Y.toAffine.FunctionField)
      (H : Module.End k (transportH1 Y)),
      (∀ P, P ≠ 0 → affineCoords Y.toAffine (e P) false = affineCoords E.toAffine P false ∧
        affineCoords Y.toAffine (e P) true = affineCoords E.toAffine P true - c) ∧
      (∀ Q, Q ≠ 0 → affineCoords E.toAffine (e.symm Q) false = affineCoords Y.toAffine Q false ∧
        affineCoords E.toAffine (e.symm Q) true = affineCoords Y.toAffine Q true + c) ∧
      (∀ P, e (a P) = b (e P)) ∧ represents Y U b ∧
      tracePullEval A e.toAddMonoidHom f.toAlgHom ∧
      tracePullEval B e.symm.toAddMonoidHom f.symm.toAlgHom ∧
      tracePullEval B b v ∧ u.comp f.toAlgHom = f.toAlgHom.comp v ∧
      transportCohomRealizes Y Y v H ∧ transportCohomMatrix Y Y H = transportCohomMatrix E E G := by
  intro Y
  obtain ⟨e,he,hi,forward,back⟩ := transport_vertical_equiv E c
  obtain ⟨f,hf,hfi⟩ := trace_linear_equiv A B e he hi
  let b := (e.toAddMonoidHom.comp a).comp e.symm.toAddMonoidHom
  let v := f.symm.toAlgHom.comp (u.comp f.toAlgHom)
  haveI := finite_kernel_of_graph ga
  haveI : Finite e.symm.toAddMonoidHom.ker :=
    Nat.finite_of_card_ne_zero (by rw [trace_equiv_kernel]; decide)
  have hv : tracePullEval B b v := trace_formula_compose B A _ _ _ _ hfi
    (trace_formula_compose A A _ _ _ _ hu hf)
  have comm (P) : e (a P) = b (e P) := by
    change e (a P) = e (a (e.symm (e P)))
    rw [e.symm_apply_apply]
  have nz : b ≠ 0 := by
    intro hz
    haveI : Infinite E.toAffine.Point := infinite_affine_points _
    obtain ⟨x,hx⟩ := (Set.toFinite (a.ker : Set E.toAffine.Point)).exists_notMem
    apply hx
    apply AddMonoidHom.mem_ker.mpr
    apply e.injective
    exact (comm x).trans ((DFunLike.congr_fun hz (e x)).trans (map_zero e).symm)
  haveI : Finite b.ker := by
    let j : b.ker → a.ker := fun Q => ⟨e.symm Q.val, by
      apply AddMonoidHom.mem_ker.mpr
      apply e.injective
      exact (show e (a (e.symm Q.val)) = 0 from Q.property).trans (map_zero e).symm⟩
    exact Finite.of_injective j (fun _ _ h => Subtype.ext (e.symm.injective (congrArg Subtype.val h)))
  obtain ⟨U,gb⟩ := graph_of_nonzero_rational Y b ((trace_rational_map_iff B B b).mpr ⟨v,hv⟩) nz
  obtain ⟨H,hH,_⟩ := transport_graph_realizes Y B b U gb v hv
  have sq : u.comp f.toAlgHom = f.toAlgHom.comp v := by
    apply AlgHom.ext
    intro z
    exact (f.apply_symm_apply (u (f z))).symm
  have hc : transportCohomRealizes Y E f.toAlgHom (transportVariablePull E (transportVertical c)) := by
    apply transport_change_generic E (transportVertical c) A e _ f.toAlgHom hf
    intro P hp
    simpa [traceChangeX,traceChangeY,transportVertical] using forward P hp
  refine ⟨e,f,b,U,v,H,forward,back,comm,gb,hf,hfi,hv,sq,hH,?_⟩
  have eq := congrArg (transportCohomMatrix E Y) (transport_cohom_square Y E sq hc hH hG)
  have id : transportCohomMatrix E Y (transportVariablePull E (transportVertical c)) = 1 :=
    transport_translate_matrix E c
  rw [transport_matrix_comp,transport_matrix_comp,id,one_mul,mul_one] at eq
  exact eq.symm

#print axioms transport_vertical_graph_matrix
end Q484.Crystal
