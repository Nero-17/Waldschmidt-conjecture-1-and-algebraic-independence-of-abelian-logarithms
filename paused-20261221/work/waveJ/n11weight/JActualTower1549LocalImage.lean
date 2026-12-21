import JActualTower1512TracePair
namespace Q484.Curve
noncomputable section
open scoped Classical
open Module WeierstrassCurve.Affine
local notation "G" => WeierstrassCurve.Affine.Point (descentCurve DescentField)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)
local notation "L" => WeierstrassCurve.Affine.Point (descentCurve DescentCompletion)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])

private theorem tower1549Inj [DecidableEq DescentField] [DecidableEq DescentCompletion] :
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
theorem tower1549LocalImage
    [DecidableEq DescentField] [DecidableEq DescentCompletion] [DecidableEq ℚ_[2]]
    [Module.Finite ℤ G] [Module.Finite ℤ B]
    (l : (Fin 5 → ℤ_[2]) →+ L) (il : Function.Injective l)
    (fl : traceIndexFinite (X := Fin 5 → ℤ_[2]) (Y := L) l)
    (c : (Fin 1 → ℤ_[2]) →+ C) (ic : Function.Injective c)
    (fc : traceIndexFinite (X := Fin 1 → ℤ_[2]) (Y := C) c) :
    let loc := (onModTwo (descentPointMap (algebraMap DescentField DescentCompletion))).comp
      (LinearMap.ker (onModTwo globalPointTrace)).subtype
    Function.Injective loc ∧
      finrank (ZMod 2) (LinearMap.range loc) = 2 ∧
      finrank (ZMod 2) (LinearMap.range ((kummerFirstModTwo DescentCompletion).comp loc)) = 2 := by
  intro loc
  obtain ⟨p,hp⟩ := tower1512TracePair l il fl c ic fc
  have hi := tower1549Inj
  have hcomp : Function.Injective ((kummerFirstModTwo DescentCompletion).comp loc) := by
    intro y z hyz
    obtain ⟨a,rfl⟩ := p.surjective y
    obtain ⟨b,rfl⟩ := p.surjective z
    apply congrArg p
    apply hi
    let ι := algebraMap DescentField DescentCompletion
    change kummerFirstModTwo DescentCompletion (onModTwo (descentPointMap ι) (p a).val) =
      kummerFirstModTwo DescentCompletion (onModTwo (descentPointMap ι) (p b).val) at hyz
    rw [hp a, hp b, kummerFirst_natural, kummerFirst_natural] at hyz
    exact hyz
  have hloc : Function.Injective loc := by
    intro y z h
    exact hcomp (congrArg (kummerFirstModTwo DescentCompletion) h)
  have hd := p.finrank_eq.symm.trans
    (show finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 by simp [Module.finrank_prod])
  exact ⟨hloc, (LinearEquiv.ofInjective loc hloc).finrank_eq.symm.trans hd,
    (LinearEquiv.ofInjective _ hcomp).finrank_eq.symm.trans hd⟩

#print axioms tower1549LocalImage
end
end Q484.Curve
