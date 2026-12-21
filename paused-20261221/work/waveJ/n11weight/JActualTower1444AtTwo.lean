import Q484.Curve.IndexTrace
import JActualTower1444Norm
namespace Q484.Curve
open Module WeierstrassCurve.Affine
open scoped Classical

set_option maxHeartbeats 1200000 in
theorem tower1444AtTwo [DecidableEq DescentField] [DecidableEq DescentCompletion] :
    ∃ σ : DescentCompletion →+* DescentCompletion,
      Function.Injective (fun j : Fin 5 => σ^[j.val]
        (algebraMap DescentField DescentCompletion descentTheta)) ∧
      ∀ a : ModTwo (descentCurve DescentField).Point,
        a ∈ Submodule.span (ZMod 2)
          ({QuotientAddGroup.mk ellipticFirst, QuotientAddGroup.mk ellipticSecond} :
            Set (ModTwo (descentCurve DescentField).Point)) →
        let loc := onModTwo (descentPointMap (algebraMap DescentField DescentCompletion))
        normFive (unitClassMap σ) (kummerFirstModTwo DescentCompletion (loc a)) = 0 ∧
        normFive (unitClassMap σ) (kummerSecondModTwo DescentCompletion (loc a)) = 0 := by
  have hd : finrank ℚ_[2] DescentCompletion = 5 := descentLocalDegree
  letI : FiniteDimensional ℚ_[2] DescentCompletion :=
    FiniteDimensional.of_finrank_pos (by rw [hd]; decide)
  letI : IsGalois ℚ_[2] DescentCompletion :=
    descentCompletionGaloisOfReduction localReduction localReductionSurjective hd
  let ι := algebraMap DescentField DescentCompletion
  have root : (ι descentTheta)^5 = (ι descentTheta)^3 + 1 := by
    simpa using congrArg ι descentThetaRelation
  obtain ⟨σ,ho,dist,_⟩ := localTwoFiveRoots hd root
  have pow (n : ℕ) (a : DescentCompletion) : σ.toRingEquiv.toRingHom^[n] a = (σ ^ n) a := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,pow_succ']
      rfl
  have distinct : Function.Injective
      (fun j : Fin 5 => σ.toRingEquiv.toRingHom^[j.val] (ι descentTheta)) := by
    simpa only [pow] using dist
  exact ⟨σ.toRingEquiv.toRingHom, distinct,
    fun a ha => tower1444NormSpan ι σ.toRingEquiv.toRingHom distinct a ha⟩

#print axioms tower1444AtTwo
end Q484.Curve
