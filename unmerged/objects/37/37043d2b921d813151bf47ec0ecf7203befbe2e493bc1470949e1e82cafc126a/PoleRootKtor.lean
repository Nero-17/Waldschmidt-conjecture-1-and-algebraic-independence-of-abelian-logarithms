import Q484.Height.RootReduction
import Q484.Height.PureTorsion
import Q484.HeightComplex.PoleRootCenter
namespace Q484.Height
open Q484.Crystal Q484.Mixed
variable {I U F L : Type} [LinearOrder I] [AddCommGroup U] [Field F] [Field L]
    [Algebra F L] [Algebra L ℂ] [IsAlgClosed L] {N : ℕ} [NeZero N]
set_option maxHeartbeats 1500000

theorem hpRootKtor (basis : killedBy N U ≃+ TorsionCoords I N)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (hroot : algebraMap L ℂ (algebraMap F L ((root 1).val.toMul : F)) =
      Complex.exp (2 * Real.pi * Complex.I / N))
    (z : killedBy N U) (w : killedBy N (PairIndex I → Additive Lˣ))
    (hw : ∀ j, Units.map (algebraMap F L).toMonoidHom (root ((basis z).2 j)).val.toMul =
      (w.val j).toMul) :
    (basis z).2 = coordinateKilledBy N (PairIndex I) (canonicalBettiRoot L N (NeZero.ne N)) w := by
  funext j
  let a := (basis z).2 j
  have h : Units.map (algebraMap F L).toMonoidHom (root 1).val.toMul =
      canonicalRoot L N (NeZero.ne N) := by
    apply Units.ext
    apply (algebraMap L ℂ).injective
    rw [canonicalRoot_spec]
    exact hroot
  have ha : root a = a.val • root 1 := by
    rw [← map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  let b : killedBy N (Additive Lˣ) := ⟨w.val j, congrFun (show N • w.val = 0 from w.property) j⟩
  change a = canonicalBettiRoot L N (NeZero.ne N) b
  refine (ZMod.natCast_zmod_val a).symm.trans (canonicalBettiRoot_pow L N (NeZero.ne N) b a.val ?_).symm
  change (w.val j).toMul = _
  rw [← hw j,← h,← map_pow]
  exact congrArg (fun t : killedBy N (Additive Fˣ) =>
    Units.map (algebraMap F L).toMonoidHom t.val.toMul) ha

#print axioms hpRootKtor
end Q484.Height
