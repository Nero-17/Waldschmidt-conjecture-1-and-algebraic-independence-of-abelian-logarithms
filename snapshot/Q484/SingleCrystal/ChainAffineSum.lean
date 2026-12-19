import Q484.HeightFull.AbscissaBaseChangeActual
open Q484.AddChange Q484.Local NumberField
namespace Q484.HeightFull
variable {K T : Type} [Field K] [NumberField K] [Fintype T]

theorem chainAffineSum (x : T → K) :
    affineHeight x ≤ ∑ i, affineHeight (fun _ : Unit => x i) := by
  classical
  let s := (size_finite x).toFinset
  have hs (v : FinitePlace K) (hv : v ∉ s) : size x v.1 = 1 := by
    by_contra h
    exact hv ((size_finite x).mem_toFinset.mpr h)
  let L := fun i => logSize (fun _ : Unit => x i)
  have h (v : AbsoluteValue K ℝ) : logSize x v ≤ ∑ i, L i v := by
    apply Real.log_le_iff_le_exp (zero_lt_one.trans_le (one_le_size x v)) |>.mpr
    apply ciSup_le
    rintro (_ | i)
    · exact (map_one v).le.trans (Real.one_le_exp (Finset.sum_nonneg fun j _ =>
        logSize_nonneg _ _))
    · have t := Real.exp_le_exp.mpr (Finset.single_le_sum (f := fun j => L j v)
        (fun j _ => logSize_nonneg _ _) (Finset.mem_univ i))
      unfold L logSize at t
      rw [Real.exp_log (zero_lt_one.trans_le (one_le_size _ v))] at t
      exact (le_size _ v ()).trans t
  rw [← cost_eq_affineHeight x s hs]
  refine le_trans (b := coefficientCost s (fun v => ∑ i, L i v.1) (fun v => ∑ i, L i v.1)) ?_ ?_
  · unfold coefficientCost
    exact add_le_add (Finset.sum_le_sum fun v _ => div_le_div_of_nonneg_right (h v.1) (by positivity))
      (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v.1) (by positivity))
  · calc
      _ = ∑ i, coefficientCost s (fun v => L i v.1) (fun v => L i v.1) := by
        simp only [coefficientCost, Finset.sum_div, Finset.mul_sum, Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun i _ => cost_le_affineHeight _ _

#print axioms chainAffineSum
end Q484.HeightFull
