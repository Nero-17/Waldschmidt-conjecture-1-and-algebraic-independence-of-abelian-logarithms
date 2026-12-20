import Q484.CrystalFull.LiftShortActionsIntegral
import Q484.CrystalFull.TransportActualEndpoint
namespace Q484.Crystal
open WeierstrassCurve Q484.CrystalFull
universe u
variable {k : Type u} [Field k] [CharZero k] [DecidableEq k] [IsAlgClosed k]
set_option maxHeartbeats 3800000

theorem transport_actual_conjugate (D : WeierstrassCurve k) [D.IsElliptic]
    (w : VariableChange k)
    (a : AddMonoid.End D.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool k)
    (ga : represents D T a) (Q : Matrix (Fin 2) (Fin 2) k) (ha : LiftShortAction D a Q) :
    let Y := w • D
    ∃ (e : D.toAffine.Point ≃+ Y.toAffine.Point)
      (b : AddMonoid.End Y.toAffine.Point) (U : Bool × Bool → MvPolynomial Bool k)
      (P : Matrix (Fin 2) (Fin 2) k),
      (∀ x, e x = traceChangePoint D w x) ∧
      (∀ x, e (a x) = b (e x)) ∧ represents Y U b ∧ LiftShortAction Y b P ∧
      P * !![(w.u:k),0;0,(↑w.u⁻¹:k)] = !![(w.u:k),0;0,(↑w.u⁻¹:k)] * Q := by
  classical
  intro Y
  obtain ⟨inst,A,u,G,hu,hG,rfl⟩ := ha
  obtain ⟨e,hx,he,hi⟩ := transport_actual_change D w
  obtain ⟨B⟩ := trace_atlas Y.toAffine
  obtain ⟨f,hf,hfi⟩ := trace_linear_equiv A B e he hi
  haveI : Finite a.ker := finite_kernel_of_graph ga
  haveI : Infinite D.toAffine.Point := infinite_affine_points _
  haveI : Finite e.symm.toAddMonoidHom.ker :=
    Nat.finite_of_card_ne_zero (by rw [trace_equiv_kernel]; decide)
  let b : AddMonoid.End Y.toAffine.Point := (e.toAddMonoidHom.comp a).comp e.symm.toAddMonoidHom
  have hb (x) : e (a x) = b (e x) := by
    change e (a x) = e (a (e.symm (e x)))
    rw [e.symm_apply_apply]
  haveI : Finite b.ker := by
    apply Finite.of_injective (fun x : b.ker => (⟨e.symm x.val,by
      apply e.injective
      rw [map_zero]
      exact x.property⟩ : a.ker))
    exact fun x y h => Subtype.ext (e.symm.injective (congrArg Subtype.val h))
  have bn : b ≠ 0 := by
    intro h
    haveI : Finite D.toAffine.Point := Finite.of_injective
      (fun x => (⟨x,by
        apply e.injective
        exact (hb x).trans ((DFunLike.congr_fun h (e x)).trans (map_zero e).symm)⟩ : a.ker))
      (fun x y eq => congrArg Subtype.val eq)
    exact not_finite D.toAffine.Point
  let v := f.symm.toAlgHom.comp (u.comp f.toAlgHom)
  have hv : tracePullEval B b v :=
    trace_formula_compose B A _ _ _ _ hfi (trace_formula_compose A A _ _ _ _ hu hf)
  obtain ⟨U,hU⟩ := graph_of_nonzero_rational Y b ((trace_rational_map_iff B B b).mpr ⟨v,hv⟩) bn
  obtain ⟨H,hH,_⟩ := transport_graph_realizes Y B b U hU v hv
  have coords : ∀ x : D.toAffine.Point, x ≠ 0 →
      affineCoords Y.toAffine (e x) false = traceChangeX w (affineCoords D.toAffine x false) ∧
      affineCoords Y.toAffine (e x) true = traceChangeY w (affineCoords D.toAffine x false)
        (affineCoords D.toAffine x true) := by
    intro x hn
    rw [hx]
    cases x with
    | zero => exact (hn rfl).elim
    | some x y h => exact ⟨rfl,rfl⟩
  have comm : u.comp f.toAlgHom = f.toAlgHom.comp v := by
    apply AlgHom.ext
    intro x
    exact (f.apply_symm_apply (u (f x))).symm
  have hm : transportCohomRealizes Y D f.toAlgHom (transportVariablePull D w) :=
    transport_change_generic D w A e coords f.toAlgHom hf
  have sq := transport_cohom_square Y D comm hm hH hG
  have mat : transportCohomMatrix Y Y H * transportVariableMatrix D w =
      transportVariableMatrix D w * transportCohomMatrix D D G := by
    change transportCohomMatrix Y Y H * transportCohomMatrix D Y (transportVariablePull D w) =
      transportCohomMatrix D Y (transportVariablePull D w) * transportCohomMatrix D D G
    rw [← transport_matrix_comp,← transport_matrix_comp,sq]
  refine ⟨e,b,U,_,hx,hb,hU,⟨inferInstance,B,v,H,hv,hH,rfl⟩,?_⟩
  have diag := transport_change_short D w (D.b₂/12) (Y.b₂/12)
    (by field_simp) (by change 12 * (Y.b₂/12) = Y.b₂; field_simp)
  rw [← diag]
  have cancel (x : k) : traceGauge x * traceGauge (-x) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [traceGauge,Matrix.mul_apply,Fin.sum_univ_two]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (traceGauge (Y.b₂/12)),cancel,Matrix.one_mul,
    ← Matrix.mul_assoc (traceGauge (D.b₂/12)),cancel,Matrix.one_mul,
    ← Matrix.mul_assoc (transportCohomMatrix Y Y H),mat,Matrix.mul_assoc]
#print axioms transport_actual_conjugate
end Q484.Crystal
