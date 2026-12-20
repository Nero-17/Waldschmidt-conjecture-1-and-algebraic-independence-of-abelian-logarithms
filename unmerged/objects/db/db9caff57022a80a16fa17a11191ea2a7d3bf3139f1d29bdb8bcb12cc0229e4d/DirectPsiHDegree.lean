import Q484.SignedFull.DirectPsiLayerDegree
import Q484.SignedFull.DirectPsiH
import Q484.Readout.FlowMass

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial
open scoped Classical
variable {I J F : Type} [Field F] [CharZero F]
set_option maxHeartbeats 1800000

theorem psiHKernel_degree (g₂ : F) (k : ℕ) :
    (psiHKernel g₂ k).totalDegree ≤ 2*(k+1) := by
  have hw (i : Fin 3) : (psiHZ g₂ 0 i).totalDegree ≤ 2 := by
    fin_cases i
    · change (X 1 : MvPolynomial (Fin 3) F).totalDegree ≤ 2
      simp
    · change (X 2 : MvPolynomial (Fin 3) F).totalDegree ≤ 2
      simp
    · change (6 * (X 1 * X 1) - C (g₂/2) : MvPolynomial (Fin 3) F).totalDegree ≤ 2
      refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
      refine (totalDegree_mul _ _).trans ?_
      rw [show (6 : MvPolynomial (Fin 3) F) = C 6 by rw [map_ofNat],totalDegree_C,zero_add]
      exact (totalDegree_mul _ _).trans (by simp)
  have he (r : ℕ) : ((hjetField (psiHZ g₂) 0)^[r] (X 1)).totalDegree ≤ 1+2*r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply',hjetField_apply]
      apply totalDegree_finsetSum_le
      intro j _
      exact (totalDegree_mul _ _).trans ((Nat.add_le_add (hw j)
        ((Q484.Readout.flowDegree_partial _ _).trans ih)).trans (by omega))
  cases k with
  | zero => simp [psiHKernel]
  | succ k =>
    rw [psiHKernel,totalDegree_neg]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    exact (he k).trans (by omega)

theorem psiHExponent_degree (g₂ : F)
    (W : Fin 3 → ChosenTotalSeries I J (ChosenGenerator I J) F) (j : I)
    (hw : ∀ i, PsiLayerDegree (W i) 2 1) :
    PsiLayerDegree (psiHExponent g₂ W j) 2 0 := by
  have hc (x : F) : PsiLayerDegree (PowerSeries.C (C (C x)) :
      ChosenTotalSeries I J (ChosenGenerator I J) F) 2 0 := by
    intro h t
    rw [PowerSeries.coeff_C]
    split
    · rw [coeff_C]; split <;> simp
    · simp
  intro n t
  rw [psiHExponent, PowerSeries.coeff_mk,coeff_sum]
  refine totalDegree_finsetSum_le fun k hk => ?_
  have ht := Finset.mem_range.mp hk
  have he := PsiLayerDegree.eval₂Hom ((PowerSeries.C.comp C).comp C) W
    (psiHKernel g₂ k) hc hw
  rw [coeff_mul]
  refine totalDegree_finsetSum_le fun uv _ => ?_
  refine (totalDegree_mul _ _).trans ((Nat.add_le_add_right
    (show (((X (.inl (.inl (j,0))) : MvPolynomial (MarkParam I J)
      (MvPolynomial (ChosenGenerator I J) F))^(k+1)).coeff uv.1).totalDegree ≤ 0 by
        rw [MvPolynomial.coeff_X_pow]; split <;> simp) _).trans ?_)
  have hg := he (n-(k+1)) uv.2
  have hd := psiHKernel_degree g₂ k
  rw [zero_add]
  exact hg.trans (by omega)

#print axioms psiHExponent_degree
end Q484.Signed.Direct
