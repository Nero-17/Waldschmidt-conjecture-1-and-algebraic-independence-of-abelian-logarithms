import Q484.CrystalFull.Deuring72VeluLong22
import Q484.Crystal.TraceChangePoint
import Q484.Crystal.TraceNoTwoTorsion

namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve WeierstrassCurve.Affine Polynomial Filter
variable {k : Type*} [Field k] [Infinite k] [IsAlgClosed k]

private theorem firstVeluEquationExt (W : WeierstrassCurve k) [W.IsElliptic]
    (D : WeierstrassCurve k)
    (h : ∀ x y, W.toAffine.Nonsingular x y → D.toAffine.Equation x y) : D = W := by
  let A : k[X] := C (W.a₂-D.a₂)*X^2 + C (W.a₄-D.a₄)*X + C (W.a₆-D.a₆)
  let B : k[X] := C (D.a₁-W.a₁)*X + C (D.a₃-W.a₃)
  have hz : A = 0 ∧ B = 0 := by
    by_contra hn
    have ne : A ≠ 0 ∨ B ≠ 0 := by
      by_cases ha : A = 0
      · exact Or.inr fun hb => hn ⟨ha,hb⟩
      · exact Or.inl ha
    haveI : Infinite W.toAffine.Point := infinite_affine_points _
    have bad := plane_finite_bad (affineOpen W.toAffine) (affineCoords W.toAffine)
      (affineCoords_inj W.toAffine) _ _ A B (affineLinear_degree W.toAffine)
      (affineCubic_degree W.toAffine) ne (affineCoords_curve W.toAffine)
    obtain ⟨p,hp,hb⟩ := ((trace_no_two_torsion W.toAffine 0).and
      bad.eventually_cofinite_notMem).exists
    apply hb
    cases p with
    | zero => exact (hp.1 rfl).elim
    | some x y hx =>
      refine ⟨by simp [affineOpen],?_⟩
      change A.eval x + B.eval x * y = 0
      have hw := (equation_iff ..).mp hx.1
      have hd := (equation_iff ..).mp (h x y hx)
      simp only [A,B,eval_add,eval_mul,eval_pow,eval_X,eval_C]
      simp only [toAffine] at hw hd
      linear_combination hd - hw
  have h₂ := congrArg (fun p : k[X] => p.coeff 2) hz.1
  have h₄ := congrArg (fun p : k[X] => p.coeff 1) hz.1
  have h₆ := congrArg (fun p : k[X] => p.coeff 0) hz.1
  have h₁ := congrArg (fun p : k[X] => p.coeff 1) hz.2
  have h₃ := congrArg (fun p : k[X] => p.coeff 0) hz.2
  simp only [A,B,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at h₂ h₄ h₆ h₁ h₃
  norm_num [sub_eq_zero] at h₂ h₄ h₆ h₁ h₃
  exact WeierstrassCurve.ext_iff.mpr ⟨h₁,h₂.symm,h₃,h₄.symm,h₆.symm⟩

set_option maxHeartbeats 1800000 in
theorem firstPeriodVeluSmoothAt [DecidableEq k] (W T : WeierstrassCurve k) [W.IsElliptic]
    (v : VariableChange k)
    (cover : ∀ U : W.toAffine.Point, U ≠ 0 → ∃ x y, T.toAffine.Equation x y ∧
      traceChangeX v x = affineCoords W.toAffine U false ∧
      traceChangeY v x y = affineCoords W.toAffine U true) :
    T.IsElliptic ∧ v • T = W := by
  have model : v • T = W := by
    apply firstVeluEquationExt W
    intro x y hxy
    obtain ⟨a,b,h,ex,ey⟩ := cover (.some x y hxy) (by simp)
    change traceChangeX v a = x at ex
    change traceChangeY v a b = y at ey
    rw [← ex,← ey]
    rw [equation_iff] at h ⊢
    simp only [traceChangeX,traceChangeY,toAffine,variableChange_def] at h ⊢
    linear_combination (↑(v.u⁻¹) : k)^6 * h
  refine ⟨?_,model⟩
  have back : T = v⁻¹ • W := by rw [← model,inv_smul_smul]
  rw [back]
  infer_instance

#print axioms firstPeriodVeluSmoothAt
end Q484.Crystal.NeroFirstCopy
