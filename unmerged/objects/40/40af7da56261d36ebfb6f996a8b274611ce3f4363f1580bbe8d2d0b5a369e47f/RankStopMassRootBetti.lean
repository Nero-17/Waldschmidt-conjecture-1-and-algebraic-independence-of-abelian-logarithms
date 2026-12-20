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
    let algL : Algebra L ℂ := τ.toRingHom.toAlgebra
    canonicalBettiRoot L N (NeZero.ne N)
      (torsionProjection N (Units.map F.val.toMonoidHom).toAdditive (root m)) = m := by
  intro algL
  have h1 : Units.map (F.val).toMonoidHom (root 1).val.toMul =
      canonicalRoot L N (NeZero.ne N) := by
    apply Units.ext
    apply (algebraMap L ℂ).injective
    change algebraMap L ℂ (F.val ((root 1).val.toMul : F)) = _
    rw [canonicalRoot_spec]
    exact hr
  have hm : (root m).val.toMul = (root 1).val.toMul ^ m.val := by
    have h : root m = m.val • root 1 := by
      rw [← map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
    exact congrArg (fun x : killedBy N (Additive Fˣ) => x.val.toMul) h
  exact (canonicalBettiRoot_pow L N (NeZero.ne N) (torsionProjection N (Units.map F.val.toMonoidHom).toAdditive (root m)) m.val
    (by change Units.map F.val.toMonoidHom (root m).val.toMul = _; rw [hm,map_pow,h1])).trans (ZMod.natCast_zmod_val m)

include hr in
theorem rankStopMassRootDescend (m : ZMod N) (z : killedBy N (Additive Lˣ)) :
    let algL : Algebra L ℂ := τ.toRingHom.toAlgebra
    canonicalBettiRoot L N (NeZero.ne N) z = m →
    Units.map F.val.toMonoidHom (root m).val.toMul = z.val.toMul := by
  intro algL hz
  have he := (canonicalBettiRoot L N (NeZero.ne N)).injective
    ((rankStopMassRootBetti τ F root hr m).trans hz.symm)
  exact congrArg (fun t : killedBy N (Additive Lˣ) => t.val.toMul) he

#print axioms rankStopMassRootBetti
#print axioms rankStopMassRootDescend
end Q484.Height



