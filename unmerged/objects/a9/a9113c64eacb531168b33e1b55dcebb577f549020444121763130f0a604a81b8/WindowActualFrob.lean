import Q484.JointCrystal.Entry75SchemeReference
import Q484.JointCrystal.Entry75PrimeDegree
import Q484.JointCrystal.Entry75BettiComparison
import Q484.SingleCrystal.WindowTransportRow

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull IsLocalRing Module
open scoped TensorProduct
set_option maxHeartbeats 9000000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false

theorem windowActualFrob
    {K : Type} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ K] [Algebra K ℂ] (B : ValuationSubring K)
    [DecidableEq (ResidueField B)] (p : ℕ) [Fact p.Prime] [CharP (ResidueField B) p]
    [Algebra (ZMod p) (ResidueField B)] [IsAlgClosed (ResidueField B)]
    (deuring : ∀ (Y : WeierstrassCurve (ResidueField B)) [Y.IsElliptic]
      (a : AddMonoid.End Y.toAffine.Point), TraceRationalMap a → a ≠ 0 →
        entry75DeuringScheme K p Y a)
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (W : WeierstrassCurve.Affine (ZMod p))
    (card : Fintype.card (ZMod p) = p ^ 1)
    [(W.baseChange (ResidueField B)).IsElliptic]
    [CharP (W.baseChange (ResidueField B)).toAffine.FunctionField p]
    [DecidableEq (W.baseChange (ResidueField B)).toAffine.FunctionField]
    (comparison : ∀ (E : WeierstrassCurve K) [E.IsElliptic] (a : AddMonoid.End E.toAffine.Point),
       ∃ (H : Type) (_ : AddCommGroup H) (_ : Module ℚ H) (_ : Basis (Fin 2) ℚ H)
         (u : Module.End ℚ H) (cmp : (ℂ ⊗[K] transportH1 E) ≃ₗ[ℂ] (H →ₗ[ℚ] ℂ)),
          ∀ [DecidableEq E.toAffine.FunctionField] (chart : TraceAtlas E.toAffine)
            (pull : E.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField)
            (G : Module.End K (transportH1 E)), tracePullEval chart a pull →
            transportCohomRealizes E E pull G → ∀ z, cmp (G.baseChange ℂ z) = (cmp z).comp u) :
    let Y := W.baseChange (ResidueField B)
    let β := pointFrob p 1 W (residuePower_fixed_of_card (K:=ResidueField B) p 1 card)
    ∀ (rat : TraceRationalMap β) (ns : ∀ n : ℤ, ∃ x, β x ≠ n • x)
      (atlas : TraceAtlas Y.toAffine)
      (dual : ↥(traceEndRing Y.toAffine) →+ ↥(traceEndRing Y.toAffine)),
      Entry75DualLaw Y atlas dual →
      ∃ (w : Y.toAffine.FunctionField →ₐ[ResidueField B] Y.toAffine.FunctionField),
        tracePullEval atlas (1 - β) w ∧
      ∃ (E : WeierstrassCurve K) (_ : E.IsElliptic) (a : AddMonoid.End E.toAffine.Point)
        (A : Matrix (Fin 2) (Fin 2) K),
        LiftShortAction E a A ∧
        A.trace = (((p : ℤ)+1-entry75PullDegree Y w : ℤ) : K) ∧ A.det = (p : K) ∧
        ∀ {T : Type} [NormedField T] [CompleteSpace T] [CharZero T]
          [IsUltrametricDist T] [NormedAlgebra ℚ_[p] T] [IsAlgClosed T]
          [IsAdicComplete (Ideal.span {(p:traceTransportBall T)}) (traceTransportBall T)]
          [Algebra K T] [IsScalarTower ℚ K T]
          (α : B →+* traceTransportBall T) [IsLocalHom α],
          (traceTransportBall T).subtype.comp α = (algebraMap K T).comp (algebraMap B K) →
          ∀ (Z : WeierstrassCurve (traceTransportBall T)) [Z.IsElliptic],
          Z.map (residue _) = Y.map (ResidueField.map α) →
          ∃! R, TransportIntegralAction B (algebraMap K T) α Y β Z R ∧
            ∃ Bcr : Matrix (Fin 2) (Fin 2) T, Bcr.det = 1 ∧
              ∀ {N : Type} [AddCommGroup N] [Module T N] (s : Basis (Fin 2) T N),
                A.map (algebraMap K T) * Bcr = Bcr *
                  (LinearMap.toMatrix s s (windowTransportEnd s R.transpose)).transpose := by
  intro Y β rat ns atlas dual norm
  obtain ⟨u,w,hu,hw,F,hF,inc,M,hM,le,V,U,E,D,hE,hD,a,r,f,Q,lift,surj,comm,
    hV,he,hd,ha,hns,hs,hr,hf,hi,coeffs,model,dec,chart,pull,cohom,ev,act,eq,
    v,hv,heq,mat,line⟩ := entry75SchemeReference B p deuring L Y β rat ns atlas dual norm
  letI : E.IsElliptic := hE
  obtain ⟨u',hu',deg⟩ := entry75PrimeDegree p W card atlas
  have du : entry75PullDegree Y u = p := by
    rw [trace_formula_unique atlas β u u' hu hu']
    exact deg
  obtain ⟨H,hH,mH,b,t,cmp,natural⟩ := comparison E a
  obtain ⟨period,add,scal,nat,regular⟩ := entry75BettiComparison E a b t cmp natural
  obtain ⟨P,X,hb,inter⟩ := entry75BettiOfLift E b period (algebraMap K ℂ)
    (Q.val.map M.val) a lift t add scal nat regular
  obtain ⟨ht,hdet,_⟩ := coeffs (algebraMap K ℂ) P X hb inter
  rw [du] at ht hdet
  refine ⟨w,hw,E,hE,a,Q.val.map M.val,lift,ht,hdet,?_⟩
  intro T _ _ _ _ _ _ _ _ _ α _ hα Z _ hz
  obtain ⟨⟨R,hR,uniq⟩,read⟩ := line α hα Z hz
  obtain ⟨G,hG,_,_,det,conj⟩ := read R hR
  refine ⟨R,⟨hR,_,det,?_⟩,fun S hS => uniq S hS.1⟩
  intro N _ _ s
  simp only [windowTransportEnd,LinearEquiv.apply_symm_apply,Matrix.transpose_transpose]
  rw [conj,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (show IsUnit _ from det.symm ▸ isUnit_one),Matrix.one_mul]

#print axioms windowActualFrob
end Q484.JointCrystal
