import Q484.Crystal.TraceFormulaExists

namespace Q484.JointCrystal
open Q484.Crystal Filter MvPolynomial
set_option maxHeartbeats 1400000

theorem entry75GraphAll {F C : Type*} [Field F] [Algebra F ℂ]
    (E : WeierstrassCurve F)
    (ev : E.toAffine.FunctionField → C → ℂ) (fc : C → C)
    (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (ha : ∀ x y, ∀ᶠ P in cofinite, ev (x+y) P = ev x P + ev y P)
    (hm : ∀ x y, ∀ᶠ P in cofinite, ev (x*y) P = ev x P * ev y P)
    (hc : ∀ a : F, ∀ᶠ P in cofinite,
      ev (algebraMap F E.toAffine.FunctionField a) P = algebraMap F ℂ a)
    (hfc : Tendsto fc cofinite cofinite)
    (hx : ∀ᶠ P in cofinite, ev (u (traceGenericX E.toAffine)) P = ev (traceGenericX E.toAffine) (fc P))
    (hy : ∀ᶠ P in cofinite, ev (u (traceGenericY E.toAffine)) P = ev (traceGenericY E.toAffine) (fc P)) :
    ∀ a, ∀ᶠ P in cofinite, ev (u a) P = ev a (fc P) := by
  classical
  let good := fun a => ∀ᶠ P in cofinite, ev (u a) P = ev a (fc P)
  have mul (a b) (ea : good a) (eb : good b) : good (a*b) := by
    unfold good
    filter_upwards [ea,eb,hm (u a) (u b),hfc.eventually (hm a b)] with P h₁ h₂ h₃ h₄
    rw [map_mul,h₃,h₁,h₂,h₄]
  have poly (p : MvPolynomial Bool F) : good (aeval (traceFormulaCoords E.toAffine) p) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C]
      unfold good
      filter_upwards [hc a,hfc.eventually (hc a)] with P h₁ h₂
      rw [AlgHom.commutes,h₁,h₂]
    | add a b h₁ h₂ =>
      rw [map_add]
      generalize aeval (traceFormulaCoords E.toAffine) a = x at h₁ ⊢
      generalize aeval (traceFormulaCoords E.toAffine) b = y at h₂ ⊢
      unfold good
      filter_upwards [h₁,h₂,ha (u x) (u y),hfc.eventually (ha x y)] with P e₁ e₂ e₃ e₄
      rw [map_add,e₃,e₁,e₂,e₄]
    | mul_X a i h =>
      rw [map_mul,aeval_X]
      apply mul _ _ h
      cases i
      · exact hx
      · exact hy
  intro a
  obtain ⟨p,q,hq,eq⟩ := trace_formula_fraction E.toAffine a
  let b := aeval (traceFormulaCoords E.toAffine) q
  have hb : good b := poly q
  have hab : good (a*b) := by
    rw [eq,div_mul_cancel₀ _ hq]
    exact poly p
  have hn : ∀ᶠ P in cofinite, ev b P ≠ 0 := by
    filter_upwards [hm b b⁻¹,hc 1] with P e e₁
    rw [map_one,map_one] at e₁
    rw [mul_inv_cancel₀ hq,e₁] at e
    exact left_ne_zero_of_mul (e.symm.trans_ne one_ne_zero)
  filter_upwards [hb,hab,hm (u a) (u b),hfc.eventually (hm a b),hfc.eventually hn]
    with P e₁ e₂ e₃ e₄ nz
  rw [map_mul,e₃,e₁,e₄] at e₂
  exact mul_right_cancel₀ nz e₂

#print axioms entry75GraphAll
end Q484.JointCrystal

