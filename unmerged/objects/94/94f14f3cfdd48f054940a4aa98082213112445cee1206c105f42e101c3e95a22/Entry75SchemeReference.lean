import Q484.JointCrystal.Entry75SchemeWave
import Q484.JointCrystal.Entry75IntegralWindow
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull IsLocalRing
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency true
theorem entry75SchemeReference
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
          ∃ v : WeierstrassCurve.VariableChange (integralPart B.toSubring F),
            v.map ((residue B).comp j) • D = Y ∧
            (∀ y, HEq (traceChangePoint D (v.map ((residue B).comp j)) (f.symm y)) y) ∧
            (∀ c d : K, 12*c = E.b₂ → 12*d = (v.map (B.toSubring.subtype.comp j) • E).b₂ →
              traceGauge (-d) * transportVariableMatrix E (v.map (B.toSubring.subtype.comp j)) * traceGauge c =
                !![(B.toSubring.subtype.comp j) v.u,0;0,(B.toSubring.subtype.comp j) (↑v.u⁻¹)]) ∧
            ∀ {T : Type} [NormedField T] [CompleteSpace T] [CharZero T]
              [IsUltrametricDist T] [NormedAlgebra ℚ_[p] T] [IsAlgClosed T]
              [IsAdicComplete (Ideal.span {(p:traceTransportBall T)}) (traceTransportBall T)]
              [Algebra K T] [IsScalarTower ℚ K T]
              (α : B →+* traceTransportBall T) [IsLocalHom α],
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
        Bp.det = 1 ∧ A = Bp⁻¹ * (Q.val.map M.val).map (algebraMap K T) * Bp := by
  obtain ⟨u,w,hu,hw,F,hF,inc,M,hM,le,V,U,E,D,hE,hD,a,r,f,Q,lift,surj,comm,
    hV,he,hd,ha,hns,hs,hr,hf,hi,mark,powers,out,coeffs,model,dec,chart,pull,cohom,ev,act,eq,win,
    v,hv,heq,mat,D₀,conj,line,dd,di,window⟩ :=
    entry75SchemeWave B p deuring L Y β rat ns atlas dual norm
  letI : E.IsElliptic := hE
  letI : D.IsElliptic := hD
  refine ⟨u,w,hu,hw,F,hF,inc,M,hM,le,V,U,E,D,hE,hD,a,r,f,Q,lift,surj,comm,
    hV,he,hd,ha,hns,hs,hr,hf,hi,coeffs,model,dec,chart,pull,cohom,ev,act,eq,
    v,hv,heq,mat,?_⟩
  intro T _ _ _ _ _ _ _ _ _ α _ hα Z _ hz
  have hπ : ‖(p:T)‖ = 1/(p:ℝ) := by
    rw [← map_natCast (algebraMap ℚ_[p] T) p, norm_algebraMap', Padic.norm_p]
    <;> simp
  obtain ⟨uniq,identify⟩ := window α hπ hα Z hz
  refine ⟨uniq,?_⟩
  intro Φ hΦ
  obtain ⟨G,hG,uniqueG,detG,detBp,eqΦ,_⟩ := identify Φ hΦ
  exact ⟨G,hG,uniqueG,detG,detBp,eqΦ⟩
#print axioms entry75SchemeReference
end Q484.JointCrystal
