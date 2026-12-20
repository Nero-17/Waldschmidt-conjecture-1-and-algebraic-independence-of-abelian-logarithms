import Q484.JointCrystal.Entry75JinNormalized
import Q484.SingleCrystal.WindowRigidSection
namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine
set_option maxHeartbeats 1600000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  [CharZero L] [IsAlgClosed L] {W : WeierstrassCurve.Affine K}
  (d : CurveBetti W L) (weilA : WindowWeil W L)

theorem entry75JinPairEq (l : Nat.Primes)
    (comparison : ∀ (x y : killedBy l.val (Point (W.baseChange L))),
      x.val = (periodTower W L d.exp d.Λ d.hexp d.hinj d.exactness d.ha).val l 0 0 →
      y.val = (periodTower W L d.exp d.Λ d.hexp d.hinj d.exactness d.ha).val l 0 1 →
      algebraMap L ℂ (((weilA.e l.val l.property.ne_zero x y).val.toMul) : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((-entry75JinForm 1 0 1 : ℤ) : ℂ) / l.val)) :
    weilA.e l.val l.property.ne_zero =
      (entry75JinNormalized d weilA).e l.val l.property.ne_zero := by
  let b := d.basis l.val l.property.ne_zero
  let r := canonicalBettiRoot L l.val l.property.ne_zero
  let e := weilA.e l.val l.property.ne_zero
  let f := (entry75JinNormalized d weilA).e l.val l.property.ne_zero
  have hx : (b.symm (1,0)).val =
      (periodTower W L d.exp d.Λ d.hexp d.hinj d.exactness d.ha).val l 0 0 := by
    rw [periodTower_fst]
    simp only [b,CurveBetti.basis,algebraicBettiBasis,bettiBasis_symm_fst]
  have hy : (b.symm (0,1)).val =
      (periodTower W L d.exp d.Λ d.hexp d.hinj d.exactness d.ha).val l 0 1 := by
    rw [periodTower_snd]
    simp only [b,CurveBetti.basis,algebraicBettiBasis,bettiBasis_symm_snd]
  have h : e (b.symm (1,0)) (b.symm (0,1)) = f (b.symm (1,0)) (b.symm (0,1)) := by
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Units.ext
    apply (algebraMap L ℂ).injective
    exact (comparison _ _ hx hy).trans (entry75JinNormalizedComparison d weilA l _ _ hx hy).symm
  change e = f
  apply AddMonoidHom.ext
  intro x
  apply AddMonoidHom.ext
  intro y
  apply r.injective
  have he := weilLevelFormula l.val r b e (weilA.alt _ l.property.ne_zero) (b x) (b y)
  have hf := weilLevelFormula l.val r b f ((entry75JinNormalized d weilA).alt _ l.property.ne_zero) (b x) (b y)
  simp only [weilLevelTransfer_apply,b.symm_apply_apply,h] at he hf
  exact he.trans hf.symm

#print axioms entry75JinPairEq
end Q484.JointCrystal
