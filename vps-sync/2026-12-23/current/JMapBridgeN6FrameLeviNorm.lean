import JMapSevenN6PowerLevi
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Congr

namespace Q484.Projection
open Filter Topology
open scoped InnerProductSpace

/- N6Kodaira, local metric at the curvature step. Supply the actual frame
and prove the potential identity near x after the local gauge change.
Use this equality for the base Levi estimate with the same c, supplying
positivity and regularity separately before passing to tensor powers. -/
/- N6Kodaira 回接须在实际局部标架和规范变换后证明 localPotential，
再对所得对角式极化以识别曲率型。 -/
theorem n6FrameLeviNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a : V → ℝ) (x z : V) (c b : ℝ)
    (localPotential : ∀ᶠ y in 𝓝 x, n6FramePotential a y = c * ‖y-z‖ ^ 2 + b) :
    ∀ v : V, n6FrameLevi a x v = c * ‖v‖ ^ 2 := by
  letI : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  let P := fun y : V => c * ‖y-z‖ ^ 2 + b
  let B : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ (E := V)
  let T : V →L[ℝ] V →L[ℝ] ℝ := c • (B + B)
  have first : fderiv ℝ P = fun y => T y - T z := by
    funext y
    have shift : HasFDerivAt (fun t : V => t-z) (ContinuousLinearMap.id ℝ V) y :=
      (hasFDerivAt_id y).sub_const z
    have deriv := (shift.norm_sq.const_mul c).add_const b
    unfold P
    rw [deriv.fderiv, ← map_sub]
    ext w
    simp only [T, B, two_smul, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]
  have agree : n6FramePotential a =ᶠ[𝓝 x] P := localPotential
  have near : fderiv ℝ (n6FramePotential a) =ᶠ[𝓝 x] fderiv ℝ P := agree.fderiv
  have hess : fderiv ℝ (fderiv ℝ (n6FramePotential a)) x = T := by
    calc
      _ = fderiv ℝ (fderiv ℝ P) x := near.fderiv_eq
      _ = T := by
        rw [first]
        exact (T.hasFDerivAt.sub_const (T z)).fderiv
  have diag (w : V) : T w w = c * (‖w‖ ^ 2 + ‖w‖ ^ 2) := by
    change c * (⟪w, w⟫_ℝ + ⟪w, w⟫_ℝ) = _
    rw [real_inner_self_eq_norm_sq]
  intro v
  unfold n6FrameLevi
  rw [hess]
  change (T v v + T (Complex.I • v) (Complex.I • v)) / 4 = _
  rw [diag,diag,norm_smul,Complex.norm_I,one_mul]
  ring

#print axioms n6FrameLeviNorm
end Q484.Projection
