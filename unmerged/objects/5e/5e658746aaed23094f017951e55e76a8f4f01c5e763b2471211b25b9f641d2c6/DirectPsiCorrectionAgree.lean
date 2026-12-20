import Q484.SignedFull.DirectPsiChartSeries
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 430000
variable {I J F R : Type} [Field F] [CharZero F] [CommRing R]
    (φ ψ : MvPolynomial (MarkParam I J) (MvPolynomial (ChosenGenerator I J) F) →+* R)
    (hC : ∀ x : F, φ (C (C x)) = ψ (C (C x)))
    (hX : ∀ j, φ (X j) = ψ (X j))
    (hU : φ (C (X (.inl ()))) = ψ (C (X (.inl ()))))
include hC in
theorem psiExp_map_agree (P : PsiSeries I J F) (h0 : PowerSeries.constantCoeff P = 0)
    (h : PowerSeries.map φ P = PowerSeries.map ψ P) :
    PowerSeries.map φ (psiExp P) = PowerSeries.map ψ (psiExp P) := by
  ext1 m
  simp only [PowerSeries.coeff_map,psiExp_coeff P h0,map_sum,map_mul,hC]
  apply Finset.sum_congr rfl
  intro k _
  rw [← PowerSeries.coeff_map,← PowerSeries.coeff_map,map_pow (PowerSeries.map φ),map_pow (PowerSeries.map ψ),h]

include hC hX hU in
theorem psiCorrection_map_agree (g : F) (n : ℕ) (row col : J → I)
    (S : PowerSeries F) (j : J) (s : Bool)
    (hW : ∀ r, PowerSeries.map φ (directPsiShift n g (row j) r) =
      PowerSeries.map ψ (directPsiShift n g (row j) r)) :
    PowerSeries.map φ (psiCorrection g n row col S j s) =
      PowerSeries.map ψ (psiCorrection g n row col S j s) := by
  let W : Fin 3 → PsiSeries I J F := directPsiShift n g (row j)
  have hp (p : MvPolynomial (Fin 3) F) :
      PowerSeries.map φ (eval₂Hom ((PowerSeries.C.comp C).comp C) W p) =
      PowerSeries.map ψ (eval₂Hom ((PowerSeries.C.comp C).comp C) W p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [hC]
    | add p q h k => rw [map_add,map_add,map_add,h,k]
    | mul_X p i h =>
      rw [map_mul,map_mul,map_mul,h]
      have hw : eval₂Hom ((PowerSeries.C.comp C).comp C) W (X i : MvPolynomial (Fin 3) F) = W i := by simp
      rw [hw]
      exact congrArg (fun v : PowerSeries R => PowerSeries.map ψ (eval₂Hom ((PowerSeries.C.comp C).comp C) W p) * v) (hW i)
  have hh : PowerSeries.map φ (psiHExponent g W (col j)) =
      PowerSeries.map ψ (psiHExponent g W (col j)) := by
    ext1 m
    simp only [PowerSeries.coeff_map,psiHExponent,PowerSeries.coeff_mk,map_sum,map_mul,map_pow,hX]
    apply Finset.sum_congr rfl
    intro k _
    rw [← PowerSeries.coeff_map,← PowerSeries.coeff_map,hp]
  have ht : PowerSeries.map φ (psiTorusExponent g n W col j) =
      PowerSeries.map ψ (psiTorusExponent g n W col j) := by
    simp only [psiTorusExponent,map_add,map_mul,PowerSeries.map_C,PowerSeries.map_X,hh,
      show C (C (n:F) * X (.inl ()) : MvPolynomial (ChosenGenerator I J) F) =
        (C (C (n:F)) * C (X (.inl ())) : MvPolynomial (MarkParam I J) (MvPolynomial (ChosenGenerator I J) F)) from map_mul _ _ _,hC,hU,hX]
  rw [psiCorrection,map_mul,map_mul]
  refine congrArg₂ (· * ·) ?_ ?_
  · ext1 m
    simp only [PowerSeries.coeff_map,psiScalarUnit_coeff,map_mul,map_pow,hX,hC]
  · unfold psiTorusExp
    apply psiExp_map_agree φ ψ hC
    · split <;> simp
    · split
      · exact ht
      · rw [map_neg,map_neg,ht]
#print axioms psiCorrection_map_agree
end
end Q484.Signed.Direct
