import Q484.MixedFull.JetConvolution

namespace Q484.QuantTheta
open Q484.Mixed MvPolynomial
open scoped Classical

theorem pureProdEval {F V : Type} [Field F] {d : ℕ}
    (x : V → F) (P : (Fin d → ℕ) → MvPolynomial V F)
    (t : (Fin d → ℕ) → F) (j : Fin d → ℕ) :
    eval x (jetConvolution P (fun k => C (t k)) j) =
      jetConvolution (fun k => eval x (P k)) t j := by
  simp only [jetConvolution, map_sum, map_mul, eval_C]

#print axioms pureProdEval
end Q484.QuantTheta
