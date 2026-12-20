import Q484.HeightFull.ChosenEndpointCenter
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.CrystalFull MvPolynomial
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    (σ : F →+* K) (g₂ : F)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 900000
#check MvPolynomial.pderiv_comm
#check MvPolynomial.pderiv_commute
#check MvPowerSeries.coeff_pderiv
#check tsum_mul_right
theorem chosenHDerivEval (w : Fin 3 → MvPowerSeries (Fin d) K) (j : Fin d)
    (a b : K) (hw : ∀ s, MvPowerSeries.pderiv j (w s) =
      MvPolynomial.eval₂Hom (MvPowerSeries.C.comp σ) w (psiHZ g₂ 0 s) * MvPowerSeries.C a +
        (if s = 0 then MvPowerSeries.C b else 0))
    (P : MvPolynomial (Fin 3) F) :
    let E := eval₂Hom (MvPowerSeries.C.comp σ) w
    MvPowerSeries.pderiv j (E P) =
      E (hjetField (psiHZ g₂) 0 P) * MvPowerSeries.C a +
      E (pderiv 0 P) * MvPowerSeries.C b := by
  intro E
  induction P using MvPolynomial.induction_on with
  | C x => simp [E,hjetField_apply,MvPowerSeries.pderiv_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add,map_add,map_add]; ring
  | mul_X p s hp =>
    rw [map_mul,Derivation.leibniz,hp,Derivation.leibniz,Derivation.leibniz,hjetField_X]
    have he : E (X s) = w s := eval₂Hom_X' _ _ _
    rw [he,hw]
    by_cases h : s = 0 <;> simp [h,pderiv_X,smul_eq_mul,Ne.symm] <;> ring
end
end Q484.Signed.Direct
