import Q484.JointCrystal.Entry75SchemeIntegral
import Q484.JointCrystal.Entry75IntegralWindow
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull IsLocalRing
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency true
theorem entry75SchemeWave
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
        (∀ (σ : K →+* ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℚ),
          C.det ≠ 0 → C * (algebraMap ℚ ℂ).mapMatrix X = σ.mapMatrix (Q.val.map M.val) * C →
          (Q.val.map M.val).trace = (((d : ℤ) + 1 - b : ℤ) : K) ∧
          (Q.val.map M.val).det = (d : K) ∧
          ∀ n : ℤ, (Q.val.map M.val - (n : Matrix (Fin 2) (Fin 2) K)).det ≠ 0) ∧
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
            let w₀ := (v.map j).map (algebraMap B K)
             ∃ D₀ : (Matrix (Fin 2) (Fin 2) M)ˣ,
               (D₀ * Q * D₀⁻¹).val.map M.val =
                 !![(w₀.u:K),0;0,(↑w₀.u⁻¹:K)] * Q.val.map M.val * !![(↑w₀.u⁻¹:K),0;0,(w₀.u:K)] ∧
               TransportIntegralLine B F M Y β V v Q D₀ ∧
               D₀.val.map M.val = !![(w₀.u:K),0;0,(↑w₀.u⁻¹:K)] ∧
               D₀.inv.map M.val = !![(↑w₀.u⁻¹:K),0;0,(w₀.u:K)] ∧
            ∀ {T : Type} [NormedField T] [CompleteSpace T] [CharZero T]
              [IsUltrametricDist T] [NormedAlgebra ℚ_[p] T] [IsAlgClosed T]
              [IsAdicComplete (Ideal.span {(p:traceTransportBall T)}) (traceTransportBall T)]
              [Algebra K T] [IsScalarTower ℚ K T]
              (α : B →+* traceTransportBall T) [IsLocalHom α],
              ‖(p:T)‖ = 1/(p:ℝ) →
              (traceTransportBall T).subtype.comp α = (algebraMap K T).comp (algebraMap B K) →
              ∀ (Z : WeierstrassCurve (traceTransportBall T)) [Z.IsElliptic],
              Z.map (residue _) = Y.map (ResidueField.map α) →
    (∃! A, TransportIntegralAction B (algebraMap K T) α Y β Z A) ∧
    ∀ A, TransportIntegralAction B (algebraMap K T) α Y β Z A →
      let j := (integralPart B.toSubring F).subtype
      let w := (v.map j).map (algebraMap B K)
      let H := (v.map j • V.map j).map α
      ∃ G, TransportLineIntrinsic Z H G ∧
        (∀ G', TransportLineIntrinsic Z H G' → G' = G) ∧ G.det = 1 ∧
        let Bp := (!![(↑w.u⁻¹:K),0;0,(w.u:K)] : Matrix (Fin 2) (Fin 2) K).map (algebraMap K T) * G
        Bp.det = 1 ∧ A = Bp⁻¹ * (Q.val.map M.val).map (algebraMap K T) * Bp ∧
          entry75WaveWindow E a cohom d b (Q.val.map M.val) p Bp := by
  have ne : β ≠ 0 := by
    obtain ⟨x,hx⟩ := ns 0
    intro h
    simp [h] at hx
  obtain ⟨u,w,hu,hw,F,hF,inc,M,hM,le,V,U,E,D,hE,hD,a,r,f,Q,lift,surj,comm,
    hV,he,hd,ha,hns,hs,hr,hf,hi,mark,powers,out,model,dec,chart,pull,cohom,ev,act,eq,win,
    v,hv,heq,mat,D₀,conj,line,dd,di,window⟩ :=
    entry75SchemeIntegral B p deuring L Y β rat ns atlas dual norm
  letI : E.IsElliptic := hE
  letI : D.IsElliptic := hD
  refine ⟨u,w,hu,hw,F,hF,inc,M,hM,le,V,U,E,D,hE,hD,a,r,f,Q,lift,surj,comm,
    hV,he,hd,ha,hns,hs,hr,hf,hi,mark,powers,out,?_,model,dec,chart,pull,cohom,ev,act,eq,win,
    v,hv,heq,mat,D₀,conj,line,dd,di,?_⟩
  · haveI : Nontrivial Y.toAffine.Point := by
      obtain ⟨x,hx⟩ := ns 0
      exact ⟨β x, (0 : ℤ) • x, hx⟩
    obtain ⟨δ,_,_,hδ,hsub⟩ := entry75GeometricDualOfPull Y atlas dual norm β u w hu hw _ _ rfl rfl
    intro σ C X hb inter
    exact entry75SpecialCoeffs E a lift β (f.toAddMonoidHom.comp r) surj comm ns _ _
      (entry75Dual β δ _ _ hδ hsub) σ C X hb inter
  intro T _ _ _ _ _ _ _ _ _ α _ hπ hα Z _ hz
  haveI := residue_algebraic_over_field B (ZMod p)
  exact entry75IntegralWindow hπ B α hα Y β rat ne line E a cohom
    (entry75PullDegree Y u) (entry75PullDegree Y w) dd di (window α hπ hα) Z hz

#print axioms entry75SchemeWave
end Q484.JointCrystal

