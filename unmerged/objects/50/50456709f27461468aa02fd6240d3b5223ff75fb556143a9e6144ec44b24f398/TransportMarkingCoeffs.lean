import Q484.CrystalFull.NormalForm
import Q484.Crystal.TraceNoTwoTorsion
import Q484.Crystal.TraceChangePoint

namespace Q484.Crystal
open Polynomial Filter WeierstrassCurve
variable {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k]
set_option maxHeartbeats 1800000

theorem transport_marking_coeffs (V : WeierstrassCurve.Affine k) [V.IsElliptic]
    (a b c d e f : k)
    (h : ∀ p : V.Point, p ≠ 0 →
      let x := affineCoords V p false
      let y := affineCoords V p true
      a*x^3 + b*x^2 + c*x + d + (e*x+f)*y = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  haveI : Infinite V.Point := infinite_affine_points V
  let P : k[X] := C a*X^3+C b*X^2+C c*X+C d
  let Q : k[X] := C e*X+C f
  have eq : P = 0 ∧ Q = 0 := by
    by_contra bad
    have nz : P.map (RingHom.id k) ≠ 0 ∨ Q.map (RingHom.id k) ≠ 0 := by
      simp only [Polynomial.map_id]
      exact not_and_or.mp bad
    obtain ⟨p,hp,hn⟩ := ((show ∀ᶠ p in cofinite, p ∈ affineOpen V from affineOpen_finite V).and
      (Q484.CrystalFull.planeCode_eventually (RingHom.id k) V P Q nz)).exists
    apply hn
    rw [Q484.CrystalFull.eval_planeCode]
    simpa only [P,Q,Polynomial.map_id,eval_add,eval_mul,eval_pow,eval_X,eval_C] using h p hp
  have cp (i : ℕ) := congrArg (fun r : k[X] => r.coeff i) eq.1
  have cq (i : ℕ) := congrArg (fun r : k[X] => r.coeff i) eq.2
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [P,coeff_C_mul,coeff_X_pow] using cp 3
  · simpa [P,coeff_C_mul,coeff_X_pow] using cp 2
  · simpa [P,coeff_C_mul,coeff_X_pow] using cp 1
  · simpa [P,coeff_C_mul,coeff_X_pow] using cp 0
  · simpa [Q,coeff_C_mul] using cq 1
  · simpa [Q,coeff_C_mul] using cq 0

theorem transport_marking_equation (V : WeierstrassCurve.Affine k) (p : V.Point) (hp : p ≠ 0) :
    let x := affineCoords V p false
    let y := affineCoords V p true
    y^2 + V.a₁*x*y + V.a₃*y = x^3 + V.a₂*x^2 + V.a₄*x + V.a₆ := by
  have h := affineCoords_curve V p hp
  simp only [affineLinear,affineCubic,eval_add,eval_mul,eval_pow,eval_X,eval_C] at h
  dsimp only
  linear_combination h

end Q484.Crystal
