import Q484.JointCrystal.Entry75MilneActual
import Q484.JointCrystal.Entry75JinWeil
import Q484.Height.RootReduction
namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine
set_option maxHeartbeats 1500000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  [CharZero L] [IsAlgClosed L] {W : WeierstrassCurve.Affine K}
  (d : CurveBetti W L) (weilA : WindowWeil W L)

noncomputable def entry75JinNormalized : WindowWeil W L :=
  entry75MilneActual d (canonicalBettiRoot L) (fun N hn g =>
    d.finiteDet N hn _ (d.weilLevelOfPerfect hn _ (weilA.perfect d N hn)) g)

theorem entry75JinNormalizedComparison :
    ∀ l : Nat.Primes, ∀ (x y : killedBy l.val (Point (W.baseChange L))),
      x.val = (periodTower W L d.exp d.Λ d.hexp d.hinj d.exactness d.ha).val l 0 0 →
      y.val = (periodTower W L d.exp d.Λ d.hexp d.hinj d.exactness d.ha).val l 0 1 →
      algebraMap L ℂ ((((entry75JinNormalized d weilA).e l.val l.property.ne_zero x y).val.toMul) : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((-entry75JinForm 1 0 1 : ℤ) : ℂ) / l.val) := by
  intro l x y hx hy
  rw [periodTower_fst] at hx
  rw [periodTower_snd] at hy
  have ex : d.basis l.val l.property.ne_zero x = (1,0) := by
    rw [show x = _ from Subtype.ext hx]
    simp [CurveBetti.basis,algebraicBettiBasis,bettiBasis_apply]
  have ey : d.basis l.val l.property.ne_zero y = (0,1) := by
    rw [show y = _ from Subtype.ext hy]
    simp [CurveBetti.basis,algebraicBettiBasis,bettiBasis_apply]
  let z : killedBy l.val (Additive Lˣ) :=
    ⟨Additive.ofMul (canonicalRoot L l.val l.property.ne_zero),
      (canonicalRoot_primitive L l.val l.property.ne_zero).pow_eq_one⟩
  have hz : canonicalBettiRoot L l.val l.property.ne_zero z = 1 := by
    simpa using canonicalBettiRoot_pow L l.val l.property.ne_zero z 1 (pow_one _).symm
  have he : (entry75JinNormalized d weilA).e l.val l.property.ne_zero x y = z := by
    apply (canonicalBettiRoot L l.val l.property.ne_zero).injective
    rw [hz]
    simp [entry75JinNormalized,entry75MilneActual,entry75MilnePair,ex,ey]
  rw [he]
  simpa [entry75JinForm,z] using canonicalRoot_spec L l.val l.property.ne_zero

#print axioms entry75JinNormalizedComparison
end Q484.JointCrystal
