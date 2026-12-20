import Q484.SingleCrystal.WindowActualNonScalar
import Q484.JointCrystal.Entry75BettiOne
import Q484.JointCrystal.Entry75SchemeReference
import Q484.JointCrystal.Entry75PrimeDegree
import Q484.JointCrystal.Entry75BettiComparison
import Q484.SingleCrystal.WindowTransportRow

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull IsLocalRing Module
open scoped TensorProduct Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false

private theorem windowActualConjOne {T : Type} [Field T]
    {C R P : Matrix (Fin 2) (Fin 2) T} (hd : C.det = 1)
    (he : R = C⁻¹ * P * C) : P * C = C * R := by
  have hu : IsUnit C.det := hd.symm ▸ isUnit_one
  rw [he,← Matrix.mul_assoc C,← Matrix.mul_assoc C,Matrix.mul_nonsing_inv C hu,Matrix.one_mul]

theorem windowActualFrobOne
    {K : Type} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ K] [Algebra K ℂ] (B : ValuationSubring K)
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) [CharP (ResidueField B) p]
    [Algebra (ZMod p) (ResidueField B)] [IsAlgClosed (ResidueField B)]
    (deuring : ∀ (Y : WeierstrassCurve (ResidueField B)) [Y.IsElliptic]
      (a : AddMonoid.End Y.toAffine.Point), TraceRationalMap a → a ≠ 0 →
        entry75DeuringScheme K p Y a)
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (W : WeierstrassCurve.Affine (ZMod p))
    (card : Fintype.card (ZMod p) = p ^ 1)
    [(W.baseChange (ResidueField B)).IsElliptic]
    [CharP (W.baseChange (ResidueField B)).toAffine.FunctionField p]
    (comparison : ∀ (E : WeierstrassCurve K) [E.IsElliptic] (a : AddMonoid.End E.toAffine.Point)
        (U : Bool × Bool → MvPolynomial Bool K), represents E U a →
        (∀ n : ℤ, ∃ x, a x ≠ n • x) →
        ∀ [DecidableEq E.toAffine.FunctionField] (chart : TraceAtlas E.toAffine)
          (pull : E.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField)
          (G : Module.End K (transportH1 E)), tracePullEval chart a pull →
          transportCohomRealizes E E pull G →
       ∃ (H : Type) (_ : AddCommGroup H) (_ : Module ℚ H) (_ : Basis (Fin 2) ℚ H)
         (u : Module.End ℚ H) (cmp : (ℂ ⊗[K] transportH1 E) ≃ₗ[ℂ] (H →ₗ[ℚ] ℂ)),
          ∀ z, cmp (G.baseChange ℂ z) = (cmp z).comp u) :
    let Y := W.baseChange (ResidueField B)
    let β := pointFrob p 1 W (residuePower_fixed_of_card (K:=ResidueField B) p 1 card)
    ∀ (atlas : TraceAtlas Y.toAffine)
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
  intro Y β atlas dual norm
  have rat : TraceRationalMap β := by
    refine ⟨fun b => MvPolynomial.X b ^ (p^1),fun _ => 1,?_⟩
    filter_upwards [affineOpen_finite Y.toAffine] with x hx
    intro b
    rw [map_one,div_one,map_pow,MvPolynomial.eval_X]
    exact ⟨one_ne_zero,(pointFrob_coords p 1 W _ x hx b).symm⟩
  obtain ⟨u',hu',deg⟩ := entry75PrimeDegree p W card atlas
  have h2 : (2:ResidueField B) ≠ 0 := by
    have h : ((2:ℕ):ResidueField B) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff (ResidueField B) p]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hp
    simpa using h
  have ns := windowPrimeNonScalar p Y h2 atlas dual norm β u' hu' deg
  have Href := entry75SchemeReference B p deuring L Y β rat ns atlas dual norm
  refine Href.elim fun u hh1 => ?_
  refine hh1.elim fun w hh2 => ?_
  refine hh2.elim fun hu hh3 => ?_
  refine hh3.elim fun hw hh4 => ?_
  refine hh4.elim fun F hh5 => ?_
  refine hh5.elim fun hF hh6 => ?_
  refine hh6.elim fun inc hh7 => ?_
  refine hh7.elim fun M hh8 => ?_
  refine hh8.elim fun hM hh9 => ?_
  refine hh9.elim fun le hh10 => ?_
  refine hh10.elim fun V hh11 => ?_
  refine hh11.elim fun U hh12 => ?_
  refine hh12.elim fun E hh13 => ?_
  refine hh13.elim fun D hh14 => ?_
  refine hh14.elim fun hE hh15 => ?_
  refine hh15.elim fun hD hh16 => ?_
  refine hh16.elim fun a hh17 => ?_
  refine hh17.elim fun r hh18 => ?_
  refine hh18.elim fun f hh19 => ?_
  refine hh19.elim fun Q hh20 => ?_
  refine hh20.elim fun lift hh21 => ?_
  refine hh21.elim fun surj hh22 => ?_
  refine hh22.elim fun comm hh23 => ?_
  refine hh23.elim fun hV hh24 => ?_
  refine hh24.elim fun he hh25 => ?_
  refine hh25.elim fun hd hh26 => ?_
  refine hh26.elim fun ha hh27 => ?_
  refine hh27.elim fun hns hh28 => ?_
  refine hh28.elim fun hs hh29 => ?_
  refine hh29.elim fun hr hh30 => ?_
  refine hh30.elim fun hf hh31 => ?_
  refine hh31.elim fun hi hh32 => ?_
  refine hh32.elim fun coeffs hh33 => ?_
  refine hh33.elim fun model hh34 => ?_
  refine hh34.elim fun dec hh35 => ?_
  refine hh35.elim fun chart hh36 => ?_
  refine hh36.elim fun pull hh37 => ?_
  refine hh37.elim fun cohom hh38 => ?_
  refine hh38.elim fun ev hh39 => ?_
  refine hh39.elim fun act hh40 => ?_
  refine hh40.elim fun eq hh41 => ?_
  refine hh41.elim fun v hh42 => ?_
  refine hh42.elim fun hv hh43 => ?_
  refine hh43.elim fun heq hh44 => ?_
  refine hh44.elim fun mat line => ?_
  letI : E.IsElliptic := hE
  letI : Infinite Y.toAffine.Point := infinite_affine_points Y.toAffine
  have du : entry75PullDegree Y u = p := by
    rw [trace_formula_unique atlas β u u' hu hu']
    exact deg
  letI := dec
  obtain ⟨H,hH,mH,b,t,cmp,natOne⟩ := comparison E a _ ha hns chart pull cohom ev act
  obtain ⟨period,add,scal,nat,regular⟩ := entry75BettiComparison E a b t cmp
    (by
      intro i
      exact @entry75BettiOne K H _ _ _ _ _ _ _ E hE a _ ha t cmp dec chart pull cohom ev act natOne i)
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
  exact windowActualConjOne det conj

#print axioms windowActualFrobOne
end Q484.JointCrystal
