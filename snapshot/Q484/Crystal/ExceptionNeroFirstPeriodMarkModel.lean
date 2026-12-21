import Q484.Crystal.TraceChangePoint
import Q484.Crystal.TraceNoTwoTorsion

namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve WeierstrassCurve.Affine Polynomial Filter
variable {k : Type*} [Field k] [Infinite k] [IsAlgClosed k]

private theorem firstMarkExt (W : WeierstrassCurve k) [W.IsElliptic]
    (D : WeierstrassCurve k)
    (h : ∀ x y, W.toAffine.Nonsingular x y → D.toAffine.Nonsingular x y) : D = W := by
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
      have hd := (equation_iff ..).mp (h x y hx).1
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

set_option maxHeartbeats 1300000 in
theorem firstPeriodMarkModel {G : Type*} [AddCommGroup G] [DecidableEq k]
    (V W : WeierstrassCurve k) [V.IsElliptic] [W.IsElliptic]
    (q : G →+ V.toAffine.Point) (β : G →+ W.toAffine.Point)
    (sb : Function.Surjective β) (hk : q.ker = β.ker)
    (u b s t : k) (hu : u ≠ 0)
    (h : ∀ P, q P ≠ 0 →
      affineCoords W.toAffine (β P) false = u^2 * affineCoords V.toAffine (q P) false + b ∧
      affineCoords W.toAffine (β P) true = u^3 * affineCoords V.toAffine (q P) true +
        s * affineCoords V.toAffine (q P) false + t) :
    ∃ v : VariableChange k, v • V = W ∧ ∀ P, q P ≠ 0 →
      affineCoords W.toAffine (β P) false = traceChangeX v (affineCoords V.toAffine (q P) false) ∧
      affineCoords W.toAffine (β P) true = traceChangeY v (affineCoords V.toAffine (q P) false)
        (affineCoords V.toAffine (q P) true) := by
  let v : VariableChange k :=
    ⟨(Units.mk0 u hu)⁻¹,-b/u^2,-s/u^3,(s*b/u^2-t)/u^3⟩
  have hv : (↑(v.u⁻¹) : k) = u := by simp [v]
  have coords (P) (hp : q P ≠ 0) :
      affineCoords W.toAffine (β P) false = traceChangeX v (affineCoords V.toAffine (q P) false) ∧
      affineCoords W.toAffine (β P) true = traceChangeY v (affineCoords V.toAffine (q P) false)
        (affineCoords V.toAffine (q P) true) := by
    rw [(h P hp).1,(h P hp).2]
    unfold traceChangeX traceChangeY
    rw [hv]
    dsimp only [v]
    constructor <;> field_simp <;> ring
  refine ⟨v,firstMarkExt W (v • V) ?_,coords⟩
  intro x y hxy
  obtain ⟨P,hP⟩ := sb (.some x y hxy)
  have hn : q P ≠ 0 := by
    change P ∉ q.ker
    rw [hk,AddMonoidHom.mem_ker,hP]
    simp
  have hc := coords P hn
  rw [hP] at hc
  generalize hq : q P = Q at hc hn
  cases Q with
  | zero => exact (hn rfl).elim
  | some a c ha =>
    change x = traceChangeX v a ∧ y = traceChangeY v a c at hc
    rw [hc.1,hc.2]
    exact (trace_change_iff V v a c).mpr ha

#print axioms firstPeriodMarkModel
end Q484.Crystal.NeroFirstCopy
