import JMapSevenN6Cutoff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace Q484.Projection
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

private def n6AntiEval (u : V) : (V →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (2 : ℝ)⁻¹ • (ContinuousLinearMap.apply ℝ ℂ u +
    Complex.I • ContinuousLinearMap.apply ℝ ℂ (Complex.I • u))

private theorem n6AntiEval_apply (u : V) (A : V →L[ℝ] ℂ) :
    n6AntiEval u A = (2 : ℝ)⁻¹ • (A u + Complex.I * A (Complex.I • u)) := rfl

theorem n6DbarClosedOfContDiff {p : V → ℂ} (hp : ContDiff ℝ 2 p) (x u v : V) :
    n6Dbar (fun y => n6Dbar p y u) x v = n6Dbar (fun y => n6Dbar p y v) x u := by
  have h₁ : ContDiff ℝ 1 (fderiv ℝ p) := hp.fderiv_right (by norm_num)
  have hd := (h₁.differentiable_one x).hasFDerivAt
  let H := fderiv ℝ (fderiv ℝ p) x
  have sym : ∀ a b, H a b = H b a := hp.contDiffAt.isSymmSndFDerivAt (by simp)
  have deriv (a : V) :
      fderiv ℝ (fun y => n6Dbar p y a) x = (n6AntiEval a).comp H :=
    ((n6AntiEval a).hasFDerivAt.comp x hd).fderiv
  change n6AntiEval v (fderiv ℝ (fun y => n6Dbar p y u) x) =
    n6AntiEval u (fderiv ℝ (fun y => n6Dbar p y v) x)
  rw [deriv,deriv]
  simp only [n6AntiEval_apply,ContinuousLinearMap.comp_apply,Complex.real_smul]
  rw [sym v u,sym v (Complex.I • u),sym (Complex.I • v) u,
    sym (Complex.I • v) (Complex.I • u)]
  ring

/-- Closedness before multiplying by the local metric weight. -/
theorem n6DbarClosed {r a : V → ℝ} {f h : V → ℂ} {eta bound : ℝ} {M : ℕ}
    (est : N6CutoffEstimate r a f h eta M bound) :
    let χ := n6Cut eta r
    let p := fun x => χ x • (f x * h x ^ M)
    ∀ x u v : V, n6Dbar (fun y => n6Dbar p y u) x v =
      n6Dbar (fun y => n6Dbar p y v) x u := by
  intro χ p
  have smooth : ContDiff ℝ ∞ p := est.2.2.2.2.1
  exact n6DbarClosedOfContDiff (smooth.of_le (by simp))

#print axioms n6DbarClosedOfContDiff
#print axioms n6DbarClosed
end
end Q484.Projection
