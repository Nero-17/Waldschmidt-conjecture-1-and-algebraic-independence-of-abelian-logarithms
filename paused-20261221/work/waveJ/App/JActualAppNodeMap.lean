import Q484.Spectral.StepRestriction
import Q484.Spectral.GaussianLaurent
namespace Q484.Spectral
open scoped Classical
theorem actualNodeMap29 {C H : Type} [DecidableEq C]
    (f : GaussianInt →+* ℂ) (m : ℕ) (z : ℂ)
    (U : Bool → Matrix H H (Polynomial GaussianInt))
    (A B : Matrix (C × H) (C × H) (Polynomial GaussianInt))
    (bit : Bool) (u v : C × H) :
    gaussianEval f m z ((if u.1 = v.1 then 1 else 0) * U bit u.2 v.2 +
      (if bit then A else B) u v) =
    wireEnd u.1 v.1 * ((U bit).map (gaussianEval f m z)) u.2 v.2 +
      (if bit then A.map (gaussianEval f m z) else B.map (gaussianEval f m z)) u v := by
  cases bit <;> by_cases huv : u.1 = v.1 <;>
    simp [Matrix.map_apply, huv, wireEnd, gaussianEval, mul_add]
#print axioms actualNodeMap29
end Q484.Spectral
