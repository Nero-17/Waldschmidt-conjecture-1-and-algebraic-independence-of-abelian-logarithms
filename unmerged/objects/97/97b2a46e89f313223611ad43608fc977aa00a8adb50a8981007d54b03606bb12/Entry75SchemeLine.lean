import Q484.CrystalFull.TransportLineDiagonal
import Q484.JointCrystal.Entry75SchemeCurve
import Q484.JointCrystal.Entry75LineWindow
import Q484.JointCrystal.Entry75ExactMarking
import Q484.JointCrystal.Entry75MarkedModel
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull IsLocalRing
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency true
theorem entry75SchemeLine
    {K : Type} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ K] (B : ValuationSubring K)
    [DecidableEq (ResidueField B)] (p : ℕ) [Fact p.Prime] [CharP (ResidueField B) p]
    [Algebra (ZMod p) (ResidueField B)]
    (deuring : ∀ (Y : WeierstrassCurve (ResidueField B)) [Y.IsElliptic]
      (a : AddMonoid.End Y.toAffine.Point), TraceRationalMap a → a ≠ 0 →
        entry75DeuringScheme K p Y a)
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (Y : WeierstrassCurve (ResidueField B)) [Y.IsElliptic]
    (β : AddMonoid.End Y.toAffine.Point)
    (rat : TraceRationalMap β)
    (ns : ∀ n : ℤ, ∃ x, β x ≠ n • x)
    [IsAlgClosed (ResidueField B)] [DecidableEq Y.toAffine.FunctionField]
    (atlas : TraceAtlas Y.toAffine)
    (dual : ↥(traceEndRing Y.toAffine) →+ ↥(traceEndRing Y.toAffine))
    (norm : Entry75DualLaw Y atlas dual) :
    ∃ (u w : Y.toAffine.FunctionField →ₐ[ResidueField B] Y.toAffine.FunctionField),
      tracePullEval atlas β u ∧ tracePullEval atlas (1 - β) w ∧
      let d := entry75PullDegree Y u
      let b := entry75PullDegree Y w
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧ ∃ M : IntermediateField ℚ K, FiniteDimensional ℚ M ∧ F ≤ M ∧
    ∃ (V : WeierstrassCurve (integralPart B.toSubring F))
      (U : Bool × Bool → MvPolynomial Bool (integralPart B.toSubring F))
      (E : WeierstrassCurve K) (D : WeierstrassCurve (ResidueField B))
      (hE : E.IsElliptic) (hD : D.IsElliptic),
      letI := hE
      letI := hD
      ∃ (a : AddMonoid.End E.toAffine.Point)
        (r : E.toAffine.Point →+ D.toAffine.Point) (f : D.toAffine.Point ≃+ Y.toAffine.Point)
        (Q : (Matrix (Fin 2) (Fin 2) M)ˣ),
        let red := f.toAddMonoidHom.comp r
        LiftShortAction E a (Q.val.map M.val) ∧ Function.Surjective red ∧
        (∀ P, red (a P) = β (red P)) ∧
        let j := (integralPart B.toSubring F).subtype
        V.IsElliptic ∧ V.map (B.toSubring.subtype.comp j) = E ∧
        V.map ((residue B).comp j) = D ∧
        represents E (MvPolynomial.map (B.toSubring.subtype.comp j) ∘ U) a ∧
        (∀ n : ℤ, ∃ x, a x ≠ n • x) ∧ Function.Surjective r ∧
        TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r ∧
        linear_marking_over B F f ∧ linear_marking_over B F f.symm ∧
        (∃ v : WeierstrassCurve.VariableChange (integralPart B.toSubring F),
          v.map ((residue B).comp j) • D = Y ∧
          ∀ c d : K, 12*c = E.b₂ → 12*d = (v.map (B.toSubring.subtype.comp j) • E).b₂ →
            traceGauge (-d) * transportVariableMatrix E (v.map (B.toSubring.subtype.comp j)) * traceGauge c =
            !![(B.toSubring.subtype.comp j) v.u,0;0,(B.toSubring.subtype.comp j) (↑v.u⁻¹)]) ∧
        (∀ m : ℕ, ∀ x, f (r ((a ^ m) x)) = (β ^ m) (f (r x))) ∧
        entry75MarkedOutput E a d b ∧
        (∃ W₀ : WeierstrassCurve M, W₀.IsElliptic ∧ W₀.map (algebraMap M K) = E) ∧
        ∃ (_ : DecidableEq E.toAffine.FunctionField) (chart : TraceAtlas E.toAffine)
          (pull : E.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField)
          (cohom : Module.End K (transportH1 E)),
          tracePullEval chart a pull ∧ transportCohomRealizes E E pull cohom ∧
          Q.val.map M.val = traceGauge (-(E.b₂/12)) * transportCohomMatrix E E cohom * traceGauge (E.b₂/12) ∧
          entry75ActualWindow E a cohom d b (Q.val.map M.val) p ∧
          ∃ v : WeierstrassCurve.VariableChange (integralPart B.toSubring F),
            v.map ((residue B).comp j) • D = Y ∧
            (∀ y, HEq (traceChangePoint D (v.map ((residue B).comp j)) (f.symm y)) y) ∧
            (∀ c d : K, 12*c = E.b₂ → 12*d = (v.map (B.toSubring.subtype.comp j) • E).b₂ →
              traceGauge (-d) * transportVariableMatrix E (v.map (B.toSubring.subtype.comp j)) * traceGauge c =
                !![(B.toSubring.subtype.comp j) v.u,0;0,(B.toSubring.subtype.comp j) (↑v.u⁻¹)]) ∧
            (let w₀ := (v.map j).map (algebraMap B K)
             ∃ D₀ : (Matrix (Fin 2) (Fin 2) M)ˣ,
               (D₀ * Q * D₀⁻¹).val.map M.val =
                 !![(w₀.u:K),0;0,(↑w₀.u⁻¹:K)] * Q.val.map M.val * !![(↑w₀.u⁻¹:K),0;0,(w₀.u:K)]) ∧
            ∀ {T : Type} [NormedField T] [CompleteSpace T] [CharZero T]
              [IsUltrametricDist T] [NormedAlgebra ℚ_[p] T] [IsAlgClosed T]
              [IsAdicComplete (Ideal.span {(p:traceTransportBall T)}) (traceTransportBall T)]
              [Algebra K T] [IsScalarTower ℚ K T]
              (α : B →+* traceTransportBall T) [IsLocalHom α],
              ‖(p:T)‖ = 1/(p:ℝ) →
              (traceTransportBall T).subtype.comp α = (algebraMap K T).comp (algebraMap B K) →
              entry75LineWindow (p:=p) B α (V.map j) (v.map j) E a cohom d b (Q.val.map M.val) := by
  obtain ⟨u,w,hu,hw,F,hF,inc,M,hM,le,V,U,E,D,hE,hD,a,r,f,Q,lift,surj,comm,
    hV,he,hd,ha,hns,hs,hr,hf,hi,mark,powers,out,model,dec,chart,pull,cohom,ev,act,eq,win⟩ :=
    entry75SchemeCurve B p deuring L Y β rat ns atlas dual norm
  letI : E.IsElliptic := hE
  letI : D.IsElliptic := hD
  obtain ⟨v,hv,hx,_,heq,mat⟩ := entry75ExactMarking D Y f hi E
  refine ⟨u,w,hu,hw,F,hF,inc,M,hM,le,V,U,E,D,hE,hD,a,r,f,Q,lift,surj,comm,
    hV,he,hd,ha,hns,hs,hr,hf,hi,mark,powers,out,model,dec,chart,pull,cohom,ev,act,eq,win,
    v,hv,heq,mat,transport_line_diagonal_conj B le v Q,?_⟩
  intro T _ _ _ _ _ _ _ _ _ α _ hπ hα
  haveI := residue_algebraic_over_field B (ZMod p)
  obtain ⟨good,gen,spec,change,graph,points⟩ := entry75MarkedModel B F V U E D Y a hV he hd ha v hv f hx
  let j := (integralPart B.toSubring F).subtype
  letI : (V.map j).IsElliptic := good
  have ne : β ≠ 0 := by
    obtain ⟨x,hx⟩ := ns 0
    intro hz
    exact hx (by simp [hz])
  exact entry75LineWindowOfActual hπ B α hα Y β rat ne (V.map j) (v.map j) D spec change f points
    E gen a _ graph _ lift r hs hr powers cohom _ _ win

#print axioms entry75SchemeLine
end Q484.JointCrystal

