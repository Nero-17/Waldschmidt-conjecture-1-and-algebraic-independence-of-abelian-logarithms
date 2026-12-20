import Q484.HeightFull.RankStopRoot
import Q484.HeightFull.RankStopMassRootActual

namespace Q484.Height

variable {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field L] [Algebra K L] [IsAlgClosed L]
    (τ : L →ₐ[K] ℂ) (F : IntermediateField K L) {N : ℕ} [NeZero N]
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (hr : ((τ.comp F.val).restrictScalars ℚ) ((root 1).val.toMul : F) =
      Complex.exp (2 * Real.pi * Complex.I / (N:ℂ)))

include hr in
theorem rankStopMassRootBetti (m : ZMod N) :
    letI : Algebra L ℂ := τ.toRingHom.toAlgebra
    canonicalBettiRoot L N (NeZero.ne N)
      (torsionProjection N (Units.map F.val.toMonoidHom).toAdditive (root m)) = m := by
  letI : Algebra L ℂ := τ.toRingHom.toAlgebra
  letI : Algebra F ℂ := (τ.comp F.val).toRingHom.toAlgebra
  letI : IsScalarTower F L ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact Q484.HeightFull.rankStopRootValue root hr m _ rfl

include hr in
theorem rankStopMassRootDescend (m : ZMod N) (z : killedBy N (Additive Lˣ)) :
    letI : Algebra L ℂ := τ.toRingHom.toAlgebra
    canonicalBettiRoot L N (NeZero.ne N) z = m →
    Units.map F.val.toMonoidHom (root m).val.toMul = z.val.toMul := by
  letI : Algebra L ℂ := τ.toRingHom.toAlgebra
  intro hz
  have he := (canonicalBettiRoot L N (NeZero.ne N)).injective
    ((rankStopMassRootBetti τ F root hr m).trans hz.symm)
  exact congrArg (fun t : killedBy N (Additive Lˣ) => t.val.toMul) he

#print axioms rankStopMassRootBetti
#print axioms rankStopMassRootDescend
end Q484.Height
