import Q484.Curve.IndexTrace
namespace Q484.Curve
noncomputable section
open scoped Classical
open Module WeierstrassCurve.Affine
section
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F] [DecidableEq ℚ_[2]]
local notation "L" => WeierstrassCurve.Affine.Point (descentCurve F)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])
private theorem tower1512NormCoordinate (lt : L →+ C) (li : C →+ L) (σ : L →+ L)
    (sum : ∀ y, y + σ y + σ (σ y) + σ (σ (σ y)) + σ (σ (σ (σ y))) = li (lt y))
    (act : UnitClasses F →ₗ[ZMod 2] UnitClasses F)
    (u : ModTwo L →ₗ[ZMod 2] UnitClasses F)
    (eqv : ∀ y, u (onModTwo σ y) = act (u y)) (y : ModTwo L) :
    normFive act (u y) = u (onModTwo li (onModTwo lt y)) := by
  let s := onModTwo σ
  have h : y + s y + s (s y) + s (s (s y)) + s (s (s (s y))) =
      onModTwo li (onModTwo lt y) := by
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective y
    exact congrArg (fun w : L => (QuotientAddGroup.mk w : ModTwo L)) (sum z)
  rw [← h]
  simp only [s, normFive, map_add, eqv, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.comp_apply]
end
local notation "G" => WeierstrassCurve.Affine.Point (descentCurve DescentField)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)
local notation "L" => WeierstrassCurve.Affine.Point (descentCurve DescentCompletion)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])

set_option maxHeartbeats 600000 in
private theorem tower1523Vanish [DecidableEq DescentField] [DecidableEq DescentCompletion]
    [DecidableEq ℚ_[2]] [FiniteDimensional ℚ_[2] DescentCompletion]
    [IsGalois ℚ_[2] DescentCompletion] (hd : finrank ℚ_[2] DescentCompletion = 5) :
    ∀ x, onModTwo (localPointTrace hd)
      (onModTwo (descentPointMap (algebraMap DescentField DescentCompletion)) (concretePair x)) = 0 := by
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
  let lt := localPointTrace hd
  let li := descentPointMap (algebraMap ℚ_[2] DescentCompletion)
  let loc := descentPointMap ι
  let act := σ.toRingEquiv.toRingHom
  intro x
  change onModTwo lt (onModTwo loc (concretePair x)) = 0
  exact (by
    have hx : onModTwo li (onModTwo lt (onModTwo loc (concretePair x))) = 0 := by
      unfold loc
      apply kummerJointInjective DescentCompletion
      rw [map_zero]
      apply Prod.ext
      · change kummerFirstModTwo DescentCompletion _ = 0
        rw [← tower1512NormCoordinate lt li (descentPointMap act) (localPointTrace_sum hd σ ho)
          (unitClassMap act) (kummerFirstModTwo DescentCompletion) (kummerFirst_natural act),
          kummerFirst_natural ι, classNormFive ι act distinct, (concretePair_norm x).1, map_zero]
      · change kummerSecondModTwo DescentCompletion _ = 0
        rw [← tower1512NormCoordinate lt li (descentPointMap act) (localPointTrace_sum hd σ ho)
          (unitClassMap act) (kummerSecondModTwo DescentCompletion) (kummerSecond_natural act),
          kummerSecond_natural ι, classNormFive ι act distinct, (concretePair_norm x).2, map_zero]
    rw [← splitFive lt li (localPointTrace_degree hd) (onModTwo lt (onModTwo loc (concretePair x))),
      hx, map_zero] )

private theorem tower1523LocalInj [DecidableEq DescentField] [DecidableEq DescentCompletion] :
    let ι := algebraMap DescentField DescentCompletion
    Function.Injective ((unitClassMap ι).comp
      ((kummerFirstModTwo DescentField).comp concretePair)) := by
    intro ι
    rw [concretePair_first]
    exact localPointFirstSpan ι (Ideal.Quotient.mk _) localFromFour descentResidueFintypeCard
      Ideal.Quotient.mk_surjective
      (fun x => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton)
      localReductionZero (by norm_num) (algebraMap DescentIntegers DescentLocalIntegers integralTheta)
      (by simpa using congrArg (algebraMap DescentIntegers DescentLocalIntegers) integralThetaRelation)
      rfl

set_option maxHeartbeats 700000 in
theorem tower1512TracePair
    [DecidableEq DescentField] [DecidableEq DescentCompletion] [DecidableEq ℚ_[2]]
    [Module.Finite ℤ G] [Module.Finite ℤ B]
    (l : (Fin 5 → ℤ_[2]) →+ L) (il : Function.Injective l)
    (fl : traceIndexFinite (X := Fin 5 → ℤ_[2]) (Y := L) l)
    (c : (Fin 1 → ℤ_[2]) →+ C) (ic : Function.Injective c)
    (fc : traceIndexFinite (X := Fin 1 → ℤ_[2]) (Y := C) c) :
    ∃ p : (ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] LinearMap.ker (onModTwo globalPointTrace),
      ∀ x, onModTwo (descentPointMap (algebraMap DescentField DescentCompletion)) (p x).val =
        onModTwo (descentPointMap (algebraMap DescentField DescentCompletion)) (concretePair x) := by
  have hd : finrank ℚ_[2] DescentCompletion = 5 := descentLocalDegree
  letI : FiniteDimensional ℚ_[2] DescentCompletion :=
    FiniteDimensional.of_finrank_pos (by rw [hd]; decide)
  letI : IsGalois ℚ_[2] DescentCompletion :=
    descentCompletionGaloisOfReduction localReduction localReductionSurjective hd
  let ι := algebraMap DescentField DescentCompletion
  let lt := localPointTrace hd
  let li := descentPointMap (algebraMap ℚ_[2] DescentCompletion)
  let loc := descentPointMap ι
  obtain ⟨r,g,ig,fg⟩ := free_lattice G
  obtain ⟨s,b,ib,fb⟩ := free_lattice B
  have hr := (index_trace_rank l il fl c ic fc).1
  have rg : finrank ℤ G = r := by
    unfold Module.finrank
    rw [rank_of_index_lattice g ig fg]
    simp
  have rb : finrank ℤ B = s := by
    unfold Module.finrank
    rw [rank_of_index_lattice b ib fb]
    simp
  rw [rg,rb] at hr
  have hg := integerLatticeDimension g ig fg
  have hb := integerLatticeDimension b ib fb
  letI : FiniteDimensional (ZMod 2) (ModTwo G) :=
    FiniteDimensional.of_finrank_pos (by rw [hg]; exact Nat.succ_pos _)
  letI : FiniteDimensional (ZMod 2) (ModTwo B) :=
    FiniteDimensional.of_finrank_pos (by rw [hb]; exact Nat.succ_pos _)
  have hdim := traceDimension globalPointTrace (descentPointMap (algebraMap ℚ DescentField))
    globalPointTrace_degree hg hb
  obtain ⟨p,hp⟩ := projectGlobalPoints globalPointTrace
    (descentPointMap (algebraMap ℚ DescentField)) globalPointTrace_degree lt li loc
    (descentPointMap (algebraMap ℚ ℚ_[2])) (globalPointTrace_comm ι hd)
    (globalPointTrace_res ι) concretePair (tower1523Vanish hd)
  have hi := tower1523LocalInj
  have pi : Function.Injective p := by
    intro x y e
    apply hi
    change unitClassMap ι (kummerFirstModTwo DescentField (concretePair x)) =
      unitClassMap ι (kummerFirstModTwo DescentField (concretePair y))
    rw [← kummerFirst_natural ι, ← kummerFirst_natural ι]
    apply congrArg (kummerFirstModTwo DescentCompletion)
    change onModTwo loc (concretePair x) = onModTwo loc (concretePair y)
    rw [← hp x, ← hp y, e]
  have eq : finrank (ZMod 2) (ZMod 2 × ZMod 2) =
      finrank (ZMod 2) (LinearMap.ker (onModTwo globalPointTrace)) := by
    rw [show finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 by simp [Module.finrank_prod]]
    exact (Nat.add_right_cancel (hdim.trans (hr.trans (Nat.add_comm s 2)))).symm
  refine ⟨LinearEquiv.ofBijective p ⟨pi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp pi⟩, ?_⟩
  intro x
  change onModTwo loc (p x).val = onModTwo loc (concretePair x)
  exact hp x

#print axioms tower1512TracePair
end
end Q484.Curve
