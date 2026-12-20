import Q484.JointCrystal.ManyPairGrid
import Q484.JointCrystal.CurveBoxBad

namespace Q484.JointCrystal
open Q484.Height Q484.Height.SigmaPeriods Q484.Height.MarkedProjection Q484.Quant
attribute [local instance] weierstrassAction
open scoped Classical

theorem pairRealInvalidTransportN7 {ι K M : Type} [Field K] [Field M] [Algebra K M]
    [DecidableEq M] {E : Option ι → WeierstrassCurve.Affine K} {N d : ℕ} [NeZero N]
    (P : (Fin d → ZMod N) → ManyNodePoints E M N)
    (π : (M ≃ₐ[K] M) → Equiv.Perm (Fin d → ZMod N))
    (hp : ∀ g y i j, P (π g y) i j = torsionTranslate N g (P y i j))
    (g : M ≃ₐ[K] M) :
    let invalid := Finset.univ.filter (fun y => ¬ manyPairValid P y)
    (∀ y, manyPairValid P (π g y) ↔ manyPairValid P y) ∧
    curveBoxBad invalid (π g) = curveBoxBad invalid (Equiv.refl _) := by
  intro invalid
  have hv (y) : manyPairValid P (π g y) ↔ manyPairValid P y := by
    constructor
    · intro h i j hz
      apply h i j
      rw [hp]
      change g • (P y i j).val = 0
      rw [hz, smul_zero]
    · intro h i j
      rw [hp]
      change g • (P y i j).val ≠ 0
      exact fun he => h i j (by simpa only [inv_smul_smul,smul_zero] using congrArg (fun z : ((E i).baseChange M).Point => g⁻¹ • z) he)
  refine ⟨hv, ?_⟩
  ext y
  rw [curveBoxBad_iff, curveBoxBad_iff]
  simp only [invalid, Finset.mem_filter, Finset.mem_univ, Equiv.refl_apply, hv]

#print axioms pairRealInvalidTransportN7
end Q484.JointCrystal


