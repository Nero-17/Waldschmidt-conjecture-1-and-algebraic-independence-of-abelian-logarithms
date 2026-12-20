import Q484.Unnumbered.ControllerAcceptedN7
namespace Q484.Unnumbered.ControllerPlan
open scoped Classical
noncomputable section
variable {n d : ℕ} (P : ControllerPlan n d) [∀ v, Fintype (P.rows v).State]

def configurationSumN7 (u : Fin n → Bool) : Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.of fun x y => if P.label x = P.label y then 1 else 0) +
    ∑ v, (2 : ℝ) ^ P.exponent v •
      (∑ a, (P.rows v).acceptedWeightN7 u
        (fun b => P.network v b.1 b.2.2.2.1 b.2.2.2.2) a)

theorem configuration_eqN7 (D : ValidPairsN6 P) (u : Fin n → Bool) :
    P.configurationSumN7 u = 1 + D.rawPairSumN7 := by
  rw [← P.finiteControllerN7 D u, P.finiteOutput_eqN7, Fintype.sum_option]
  unfold configurationSumN7
  change P.output u none + _ = _
  congr 1
  exact Finset.sum_congr rfl (fun v _ => P.acceptedOutputN7 u v)

end
#print axioms configuration_eqN7
end Q484.Unnumbered.ControllerPlan
