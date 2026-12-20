import Q484.CrystalFull.JetModelEtaleTorsion
namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve.Affine MvPolynomial
noncomputable section
set_option maxHeartbeats 1200000
variable {A F : Type} [CommRing A] [CommRing F] [Algebra A F]

def jetModelEquationPolynomial (W : WeierstrassCurve A) : MvPolynomial Bool A :=
  X true ^ 2 + C W.a₁ * X false * X true + C W.a₃ * X true -
    (X false ^ 3 + C W.a₂ * X false ^ 2 + C W.a₄ * X false + C W.a₆)

/-- The unsquared equation in the affine coordinate ring. -/
def jetModelDivisionPolynomial (W : WeierstrassCurve A) (n : ℤ) : MvPolynomial Bool A :=
  Polynomial.aeval (X false : MvPolynomial Bool A) (W.preΨ n) *
    if Even n then 2 * X true + C W.a₁ * X false + C W.a₃ else 1

def jetModelDivisionIdeal (W : WeierstrassCurve A) (n : ℤ) : Ideal (MvPolynomial Bool A) :=
  Ideal.span {jetModelEquationPolynomial W,jetModelDivisionPolynomial W n}

theorem jetModelEquationPolynomial_eval (W : WeierstrassCurve A) (v : Bool → F) :
    aeval v (jetModelEquationPolynomial W) = 0 ↔
      (W.map (algebraMap A F)).toAffine.Equation (v false) (v true) := by
  rw [equation_iff']
  simp [jetModelEquationPolynomial,WeierstrassCurve.map]

theorem jetModelTwoSquare (W : WeierstrassCurve F) (x y : F)
    (h : W.toAffine.Equation x y) :
    (2*y+W.a₁*x+W.a₃)^2 = W.Ψ₂Sq.eval x := by
  rw [equation_iff'] at h
  simp [WeierstrassCurve.Ψ₂Sq,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆]
  linear_combination 4*h

theorem jetModelDivisionPolynomial_sq (W : WeierstrassCurve A) (v : Bool → F) (n : ℤ)
    (h : (W.map (algebraMap A F)).toAffine.Equation (v false) (v true)) :
    (aeval v (jetModelDivisionPolynomial W n))^2 =
      ((W.map (algebraMap A F)).ΨSq n).eval (v false) := by
  have e : aeval v (Polynomial.aeval (X false : MvPolynomial Bool A) (W.preΨ n)) =
      ((W.map (algebraMap A F)).preΨ n).eval (v false) := by
    rw [WeierstrassCurve.map_preΨ,Polynomial.eval_map,← Polynomial.aeval_def,
      ← Polynomial.aeval_algHom_apply,aeval_X]
  rw [jetModelDivisionPolynomial,map_mul,e,mul_pow,WeierstrassCurve.ΨSq,
    Polynomial.eval_mul,Polynomial.eval_pow]
  by_cases hn : Even n
  · rw [if_pos hn,if_pos hn,← jetModelTwoSquare _ _ _ h]
    simp [WeierstrassCurve.map]
  · simp [hn]

theorem jetModelDivisionIdeal_zeros {F : Type} [Field F] [Algebra A F] (W : WeierstrassCurve A) (v : Bool → F) (n : ℤ) :
    (∀ p ∈ jetModelDivisionIdeal W n, aeval v p = 0) ↔
      (W.map (algebraMap A F)).toAffine.Equation (v false) (v true) ∧
      ((W.map (algebraMap A F)).ΨSq n).eval (v false) = 0 := by
  change jetModelDivisionIdeal W n ≤ RingHom.ker (aeval v).toRingHom ↔ _
  rw [jetModelDivisionIdeal,Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
  change (aeval v (jetModelEquationPolynomial W) = 0 ∧ aeval v (jetModelDivisionPolynomial W n) = 0) ↔ _
  rw [jetModelEquationPolynomial_eval]
  exact and_congr_right fun h => by rw [← jetModelDivisionPolynomial_sq W v n h,sq_eq_zero_iff]
end
end Q484.CrystalFull
