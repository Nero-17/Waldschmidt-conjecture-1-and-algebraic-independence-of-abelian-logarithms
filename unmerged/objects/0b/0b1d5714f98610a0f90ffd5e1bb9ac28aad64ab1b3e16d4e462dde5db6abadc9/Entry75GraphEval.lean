import Q484.Crystal.TraceFormulaCompose
import Q484.CrystalFull.LiftGraph
import Q484.Crystal.InfPoints

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Filter MvPolynomial
set_option maxHeartbeats 3000000
theorem entry75GraphEval {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [DecidableEq F]
    [Algebra F ℂ] (E : WeierstrassCurve F) [E.IsElliptic] [DecidableEq E.toAffine.FunctionField]
    (A : TraceAtlas E.toAffine) (a : AddMonoid.End E.toAffine.Point)
    (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField) (hu : tracePullEval A a u)
    (T : Bool × Bool → MvPolynomial Bool F) (ha : represents E T a)
    (W : WeierstrassCurve ℂ) [W.IsElliptic] (f : AddMonoid.End W.toAffine.Point)
    (hf : represents W (MvPolynomial.map (algebraMap F ℂ) ∘ T) f)
    (ev : E.toAffine.FunctionField → W.toAffine.Point → ℂ)
    (add : ∀ x y, ∀ᶠ P in cofinite, ev (x+y) P = ev x P + ev y P)
    (mul : ∀ x y, ∀ᶠ P in cofinite, ev (x*y) P = ev x P * ev y P)
    (const : ∀ x : F, ∀ᶠ P in cofinite, ev (algebraMap F E.toAffine.FunctionField x) P = algebraMap F ℂ x)
    (hx : ∀ P ≠ 0, ev (traceGenericX E.toAffine) P = affineCoords W.toAffine P false)
    (hy : ∀ P ≠ 0, ev (traceGenericY E.toAffine) P = affineCoords W.toAffine P true) :
    (∀ᶠ P in cofinite, ev (u (traceGenericX E.toAffine)) P = ev (traceGenericX E.toAffine) (f P)) ∧
    (∀ᶠ P in cofinite, ev (u (traceGenericY E.toAffine)) P = ev (traceGenericY E.toAffine) (f P)) := by
  letI : Infinite E.toAffine.Point := infinite_affine_points E.toAffine
  let X := traceFormulaCoords E.toAffine
  have co (b : Bool) (P : W.toAffine.Point) (hn : P ≠ 0) :
      ev (X b) P = affineCoords W.toAffine P b := by
    cases b
    · exact hx P hn
    · exact hy P hn
  unfold tracePullEval at hu
  unfold represents at ha hf
  have poly (R : MvPolynomial Bool F) : ∀ᶠ P in cofinite,
      ev (aeval X R) P = eval (affineCoords W.toAffine P) (MvPolynomial.map (algebraMap F ℂ) R) := by
    induction R using MvPolynomial.induction_on with
    | C x =>
      simp only [aeval_C, MvPolynomial.map_C, eval_C]
      exact const x
    | add R S hr hs =>
      filter_upwards [hr,hs,add (aeval X R) (aeval X S)] with P h k l
      rw [map_add,l,h,k,map_add,map_add]
    | mul_X R b hr =>
      filter_upwards [hr,hf,mul (aeval X R) (X b)] with P h g k
      rw [map_mul,aeval_X,k,h,co b P g.1,map_mul,MvPolynomial.map_X,map_mul,eval_X]
  have result (b : Bool) : ∀ᶠ P in cofinite, ev (u (X b)) P = ev (X b) (f P) := by
    let R := T (false,b)
    let S := T (true,b)
    have den : aeval X S ≠ 0 := by
      intro hz
      obtain ⟨P,g,h⟩ := (ha.and (trace_polynomial_formula A S)).exists
      apply g.2.1 b
      change eval (affineCoords E.toAffine P) S = 0
      change (A.F P (aeval X S)).coeff 0 = _ at h
      rw [← h,hz,map_zero,HahnSeries.coeff_zero]
    have rat : u (X b) = aeval X R / aeval X S := by
      apply trace_function_injective A.F A.regular
      apply Germ.coe_eq.mpr
      filter_upwards [ha,hu,trace_rational_formula A R S] with P g l k
      have c : (A.F P (u (X b))).coeff 0 = affineCoords E.toAffine (a P) b := by
        cases b
        · exact l.1
        · exact l.2
      exact c.trans ((g.2.2.2 b).trans (k (g.2.1 b)).symm)
    filter_upwards [hf,poly R,poly S,mul (u (X b)) (aeval X S)] with P g h k m
    rw [co b (f P) g.2.2.1,g.2.2.2 b]
    apply (eq_div_iff (g.2.1 b)).mpr
    rw [rat,div_mul_cancel₀ _ den,h,k] at m
    rw [rat]
    exact m.symm
  exact ⟨result false,result true⟩

#print axioms entry75GraphEval
end Q484.JointCrystal
