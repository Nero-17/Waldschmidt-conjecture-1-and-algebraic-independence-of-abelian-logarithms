import Q484.SingleCrystal.WindowWeil
import Q484.Height.PeriodTower
namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {W : WeierstrassCurve.Affine K} (d : CurveBetti W L) (weilA : WindowWeil W L)

def entry75JinForm (ε : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![0,-ε; ε,0]

theorem entry75JinForm_spec (ε : ℤ) (hu : IsUnit ε) :
    (∀ i j, entry75JinForm ε i j = -entry75JinForm ε j i) ∧
    IsUnit (entry75JinForm ε).det ∧ -entry75JinForm ε 0 1 = ε := by
  refine ⟨?_,?_,by simp [entry75JinForm]⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [entry75JinForm]
  · simpa [entry75JinForm,Matrix.det_fin_two] using hu.mul hu

theorem entry75JinWeil (ε : ℤ)
    (formula : ∀ (l : Nat.Primes) (x y : killedBy l.val (Point (W.baseChange L)))
      (u v : ℤ × ℤ), complexPointEmbedding W L x.val = d.exp (d.Λ u / l.val) →
      complexPointEmbedding W L y.val = d.exp (d.Λ v / l.val) →
      algebraMap L ℂ (((weilA.e l.val l.property.ne_zero x y).val.toMul) : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((ε * (u.1*v.2-u.2*v.1) : ℤ) : ℂ) / l.val)) :
    ∀ l : Nat.Primes, ∀ (x y : killedBy l.val (Point (W.baseChange L))),
      x.val = (periodTower W L d.exp d.Λ d.hexp d.hinj d.exactness d.ha).val l 0 0 →
      y.val = (periodTower W L d.exp d.Λ d.hexp d.hinj d.exactness d.ha).val l 0 1 →
      algebraMap L ℂ (((weilA.e l.val l.property.ne_zero x y).val.toMul) : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((-entry75JinForm ε 0 1 : ℤ) : ℂ) / l.val) := by
  intro l x y hx hy
  have h (i : Fin 2) :
      complexPointEmbedding W L ((periodTower W L d.exp d.Λ d.hexp d.hinj d.exactness d.ha).val l 0 i)
        = d.exp (d.Λ (periodVector i) / l.val) := by
    rw [periodTower_complex]
    simp [Rat.smul_def,div_eq_mul_inv,mul_comm]
  have h₁ : complexPointEmbedding W L x.val = d.exp (d.Λ (1,0) / l.val) := by
    rw [hx]; exact h 0
  have h₂ : complexPointEmbedding W L y.val = d.exp (d.Λ (0,1) / l.val) := by
    rw [hy]; exact h 1
  simpa [entry75JinForm] using formula l x y (1,0) (0,1) h₁ h₂

#print axioms entry75JinWeil
#print axioms entry75JinForm_spec
end Q484.JointCrystal
