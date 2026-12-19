import Q484.MixedSlots.ThreeShiftUniformManyN6

namespace Q484.Crystal.NeroFirstCopy
open Q484.Crystal Q484.JointCrystal Q484.MixedSlots
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

theorem firstPeriodOrientationFamily {K I : Type} [Field K] (L : Type) [Field L]
    [Algebra K L] [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L] [CharZero L]
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (count : TraceTorsionCount.{0} 0)
    (Y : I → WeierstrassCurve.Affine K) (Z : I × Fin 4 → WeierstrassCurve.Affine K)
    [∀ i, (Y i).IsElliptic] [∀ l, (Z l).IsElliptic] :
    ∃ (bet : ∀ i, CurveBetti (Y i) L) (out : ∀ l, CurveBetti (Z l) L)
      (hi : ∀ i, LinearIndependent ℝ ![(bet i).Λ (1,0),(bet i).Λ (0,1)])
      (hi' : ∀ l, LinearIndependent ℝ ![(out l).Λ (1,0),(out l).Λ (0,1)]),
      (∀ i, 0 < ((bet i).Λ (1,0) / (bet i).Λ (0,1)).im) ∧
      (∀ l, 0 < ((out l).Λ (1,0) / (out l).Λ (0,1)).im) ∧
      (∀ f : Fin 3 → I, ∀ j : Fin 3,
        threeShiftParam (E := fun t => Y (f t)) (fun t => bet (f t)) (fun t => hi (f t)) j ∧
        (threeShiftPeriods (E := fun t => Y (f t)) (fun t => bet (f t))
          (fun t => hi (f t)) j).det = 2 * Real.pi * Complex.I) ∧
      (∀ f : Fin 3 → I × Fin 4, ∀ j : Fin 3,
        threeShiftParam (E := fun t => Z (f t)) (fun t => out (f t)) (fun t => hi' (f t)) j ∧
        (threeShiftPeriods (E := fun t => Z (f t)) (fun t => out (f t))
          (fun t => hi' (f t)) j).det = 2 * Real.pi * Complex.I) := by
  let E : I ⊕ (I × Fin 4) → WeierstrassCurve.Affine K := Sum.elim Y Z
  letI : ∀ i, (E i).IsElliptic := by
    rintro (i|l)
    · change (Y i).IsElliptic
      infer_instance
    · change (Z l).IsElliptic
      infer_instance
  obtain ⟨d,h,o,p⟩ := threeShiftUniformManyN6 L lattice uniform count E
  exact ⟨fun i => d (.inl i), fun l => d (.inr l),
    fun i => h (.inl i), fun l => h (.inr l),
    fun i => o (.inl i), fun l => o (.inr l),
    fun f j => p (fun t => .inl (f t)) j, fun f j => p (fun t => .inr (f t)) j⟩

#print axioms firstPeriodOrientationFamily
end Q484.Crystal.NeroFirstCopy
