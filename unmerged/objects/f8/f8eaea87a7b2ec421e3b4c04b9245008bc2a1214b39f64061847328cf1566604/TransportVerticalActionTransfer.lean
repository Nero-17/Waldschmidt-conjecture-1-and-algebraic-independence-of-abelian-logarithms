import Q484.CrystalFull.TransportVerticalReference
import Q484.CrystalFull.TransportAvoidKernelRational
import Q484.CrystalFull.LiftShortAction
namespace Q484.Crystal
open Q484.CrystalFull WeierstrassCurve
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
set_option maxHeartbeats 2500000

theorem transport_vertical_atlas_unique (E : WeierstrassCurve F) [E.IsElliptic]
    {i j : DecidableEq E.toAffine.FunctionField}
    (A : @TraceAtlas F _ _ E.toAffine _ i) (B : @TraceAtlas F _ _ E.toAffine _ j)
    (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool F)
    (ga : represents E T a)
    (p u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (hp : letI := i; tracePullEval A a p) (hu : letI := j; tracePullEval B a u) : p = u := by
  have h₁ := (letI := i; transport_vertical_pull_formula A a p hp T ga)
  have h₂ := (letI := j; transport_vertical_pull_formula B a u hu T ga)
  have h (b : Bool) := (h₁ b).trans (h₂ b).symm
  exact trace_generic_ext E.toAffine p u (h false) (h true)

theorem transport_vertical_action_transfer (E : WeierstrassCurve F) [E.IsElliptic] (c : F)
    [dec : DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool F)
    (ga : represents E T a) (Q : Matrix (Fin 2) (Fin 2) F) (act : LiftShortAction E a Q)
    (p : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField) (hp : tracePullEval A a p) :
    let Y := transportVertical c • E
    ∃ (e : E.toAffine.Point ≃+ Y.toAffine.Point)
      (m : Y.toAffine.FunctionField ≃ₐ[F] E.toAffine.FunctionField)
      (b : AddMonoid.End Y.toAffine.Point) (U : Bool × Bool → MvPolynomial Bool F),
      (∀ P, P ≠ 0 → affineCoords Y.toAffine (e P) false = affineCoords E.toAffine P false ∧
        affineCoords Y.toAffine (e P) true = affineCoords E.toAffine P true - c) ∧
      (∀ P, e (a P) = b (e P)) ∧ represents Y U b ∧ LiftShortAction Y b Q ∧
      m (traceGenericX Y.toAffine) = traceGenericX E.toAffine ∧
      m (traceGenericY Y.toAffine) = traceGenericY E.toAffine - algebraMap F E.toAffine.FunctionField c ∧
      ∀ [DecidableEq Y.toAffine.FunctionField] (B : TraceAtlas Y.toAffine)
        (u : Y.toAffine.FunctionField →ₐ[F] Y.toAffine.FunctionField),
        tracePullEval B b u → p.comp m.toAlgHom = m.toAlgHom.comp u := by
  classical
  intro Y
  obtain ⟨inst,A₀,p₀,G,h₀,hG,hQ⟩ := act
  have ei : inst = dec := Subsingleton.elim _ _
  subst inst
  have eq := transport_vertical_atlas_unique E A A₀ a T ga p p₀ hp h₀
  subst p₀
  obtain ⟨B⟩ := trace_atlas Y.toAffine
  obtain ⟨e,m,b,U,v,H,forward,_,comm,gb,hm,_,hv,sq,hH,hmat⟩ :=
    transport_vertical_graph_matrix E c A B a T ga p hp G hG
  obtain ⟨hx,hy⟩ := transport_vertical_graph_coords E A c e forward m hm
  have he : Y.b₂ = E.b₂ := by simp [Y,transportVertical,b₂,variableChange_def]
  refine ⟨e,m,b,U,forward,comm,gb,⟨inferInstance,B,v,H,hv,hH,?_⟩,hx,hy,?_⟩
  · rw [he,hmat,hQ]
  intro _ B' u hu
  rw [← transport_vertical_atlas_unique Y B B' b U gb v u hv hu]
  exact sq
#print axioms transport_vertical_action_transfer
theorem transport_vertical_action_transfer_cast (E : WeierstrassCurve F) [E.IsElliptic] (c : F)
    [dec : DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool F)
    (ga : represents E T a) (Q : Matrix (Fin 2) (Fin 2) F) (act : LiftShortAction E a Q)
    (p : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField) (hp : tracePullEval A a p) 
    (Y : WeierstrassCurve F) [Y.IsElliptic] (hY : Y = transportVertical c • E) :
    ∃ (e : E.toAffine.Point ≃+ Y.toAffine.Point)
      (m : Y.toAffine.FunctionField ≃ₐ[F] E.toAffine.FunctionField)
      (b : AddMonoid.End Y.toAffine.Point) (U : Bool × Bool → MvPolynomial Bool F),
      (∀ P, P ≠ 0 → affineCoords Y.toAffine (e P) false = affineCoords E.toAffine P false ∧
        affineCoords Y.toAffine (e P) true = affineCoords E.toAffine P true - c) ∧
      (∀ P, e (a P) = b (e P)) ∧ represents Y U b ∧ LiftShortAction Y b Q ∧
      m (traceGenericX Y.toAffine) = traceGenericX E.toAffine ∧
      m (traceGenericY Y.toAffine) = traceGenericY E.toAffine - algebraMap F E.toAffine.FunctionField c ∧
      ∀ [DecidableEq Y.toAffine.FunctionField] (B : TraceAtlas Y.toAffine)
        (u : Y.toAffine.FunctionField →ₐ[F] Y.toAffine.FunctionField),
        tracePullEval B b u → p.comp m.toAlgHom = m.toAlgHom.comp u := by
  subst Y
  exact transport_vertical_action_transfer E c A a T ga Q act p hp
#print axioms transport_vertical_action_transfer_cast
end Q484.Crystal

