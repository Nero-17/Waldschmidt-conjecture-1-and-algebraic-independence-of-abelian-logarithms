import Q484.MixedSlots.ThreeShiftUniform

namespace Q484.MixedSlots
open Q484.Crystal Q484.JointCrystal
set_option maxHeartbeats 2000000

theorem threeShiftUniformManyN6 {K I : Type} [Field K] (L : Type) [Field L]
    [Algebra K L] [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L] [CharZero L]
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (count : TraceTorsionCount.{0} 0)
    (E : I → WeierstrassCurve.Affine K) [∀ i, (E i).IsElliptic] :
    ∃ (d : ∀ i, CurveBetti (E i) L)
      (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)]),
      (∀ i, 0 < ((d i).Λ (1,0) / (d i).Λ (0,1)).im) ∧
      ∀ f : Fin 3 → I, ∀ j : Fin 3,
        threeShiftParam (E := fun t => E (f t)) (fun t => d (f t)) (fun t => hi (f t)) j ∧
        (threeShiftPeriods (E := fun t => E (f t)) (fun t => d (f t))
          (fun t => hi (f t)) j).det = 2 * Real.pi * Complex.I := by
  choose d hi par orient det using fun i : I =>
    threeShiftUniform L lattice uniform count (fun _ : Fin 3 => E i)
  refine ⟨fun i => d i 0, fun i => hi i 0, fun i => orient i 0, ?_⟩
  intro f j
  exact ⟨par (f j) 0, det (f j) 0⟩

#print axioms threeShiftUniformManyN6
end Q484.MixedSlots
