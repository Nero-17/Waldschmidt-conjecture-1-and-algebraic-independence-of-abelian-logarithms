import Q484.JointCrystal.Entry75JinRigid
import Q484.JointCrystal.Entry75JinWeil
namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {W : WeierstrassCurve.Affine K} (d : CurveBetti W L) (weilA : WindowWeil W L)
theorem entry75JinWeilInverse (ε : ℤ)
    (formula : ∀ (l : Nat.Primes) (x y : killedBy l.val (Point (W.baseChange L)))
      (u v : ℤ × ℤ), complexPointEmbedding W L x.val = d.exp (d.Λ u / l.val) →
      complexPointEmbedding W L y.val = d.exp (d.Λ v / l.val) →
      algebraMap L ℂ (((weilA.e l.val l.property.ne_zero x y).val.toMul) : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((ε * (u.1*v.2-u.2*v.1) : ℤ) : ℂ) / l.val)) :
    ∀ l : Nat.Primes, ∀ (x y : killedBy l.val (Point (W.baseChange L))),
      x.val = (periodTower W L d.exp d.Λ d.hexp d.hinj d.exactness d.ha).val l 0 0 →
      y.val = (periodTower W L d.exp d.Λ d.hexp d.hinj d.exactness d.ha).val l 0 1 →
      algebraMap L ℂ ((((entry75JinInverse weilA).e l.val l.property.ne_zero x y).val.toMul) : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((-entry75JinForm (-ε) 0 1 : ℤ) : ℂ) / l.val) := by
  intro l x y hx hy
  have h := entry75JinWeil d weilA ε formula l x y hx hy
  change algebraMap L ℂ ((((weilA.e l.val l.property.ne_zero x y).val.toMul)⁻¹ : Lˣ) : L) = _
  rw [Units.val_inv_eq_inv_val,map_inv₀,h,← Complex.exp_neg]
  congr 1
  simp [entry75JinForm]
  <;> ring

#print axioms entry75JinWeilInverse
end Q484.JointCrystal
