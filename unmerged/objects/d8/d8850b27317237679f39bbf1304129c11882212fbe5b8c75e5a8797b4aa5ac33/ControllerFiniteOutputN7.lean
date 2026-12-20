import Q484.Unnumbered.ControllerFiniteRowsN7
import Q484.Unnumbered.AppBRawPairN7
namespace Q484.Unnumbered.ControllerPlan
open scoped Classical
noncomputable section
variable {n d : ℕ} (P : ControllerPlan n d)

def finiteOutputN7 (u : Fin n → Bool) : Option P.V → Matrix (Fin d) (Fin d) ℝ
  | none => Matrix.of fun x y => if P.label x = P.label y then 1 else 0
  | some v => (2 : ℝ) ^ P.exponent v •
      ∑ t : (P.rows v).FiniteRowsN7 u, P.network v t.pair t.left t.right

theorem finiteOutput_eqN7 (u : Fin n → Bool) : P.finiteOutputN7 u = P.output u := by
  funext j
  cases j with
  | none => rfl
  | some v =>
    rw [finiteOutputN7, output, ← (P.rows v).finiteTraceN7_sum u
      (fun t => P.network v t.pair t.left t.right)]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro t _
    change P.network v t.pair t.left t.right =
      P.network v t.pair ((P.rows v).tape t.pair) ((P.rows v).tape t.pair)
    rw [funext t.agree, funext t.pin]

theorem finiteControllerN7 (D : ValidPairsN6 P) (u : Fin n → Bool) :
    (∑ s, P.finiteOutputN7 u s) = 1 + D.rawPairSumN7 := by
  rw [P.finiteOutput_eqN7, D.rawPairSum_eqN7, D.terms, P.total]

end
#print axioms finiteControllerN7
end Q484.Unnumbered.ControllerPlan
