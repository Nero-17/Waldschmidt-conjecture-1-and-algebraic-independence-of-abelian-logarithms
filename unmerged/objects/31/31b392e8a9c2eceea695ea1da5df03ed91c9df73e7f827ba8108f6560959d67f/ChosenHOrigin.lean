import Q484.HeightFull.ChosenEndpointTorus
import Q484.HeightFull.HJetMatch
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.CrystalFull MvPolynomial
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    (σ : F →+* K) (g₂ : F)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1600000

theorem chosenHKernelOrigin (w : Fin 3 → K) {x y b : ℕ → K}
    (jet : HJet x y b (σ g₂)) (hx : w 1 = x 0) (hy : w 2 = y 0) (hb : w 0 = b 0)
    (m : ℕ) : eval₂Hom σ w (psiHKernel g₂ m) =
      PowerSeries.coeff (m+1) (hJetKernel x (b 0)) := by
  letI : Algebra F K := σ.toAlgebra
  have hj := physical_hjet (psiHZ g₂) 0 w 1 2 0 g₂ rfl rfl rfl
  have h := hj.uniq jet ((physicalJet_zero _ _ _ _).trans hx)
    ((physicalJet_zero _ _ _ _).trans hy) ((physicalJet_zero _ _ _ _).trans hb)
  cases m with
  | zero => simp [psiHKernel,hJetKernel,hb]
  | succ m =>
    have he : eval₂Hom σ w ((hjetField (psiHZ g₂) 0)^[m] (X 1)) = x m := by
      have ht := (h m).1
      rw [physicalJet,hjetWord] at ht
      exact ht
    rw [psiHKernel,map_neg,map_mul,eval₂Hom_C,map_inv₀,map_natCast,he,hJetKernel,PowerSeries.coeff_mk]
    simp only [div_eq_mul_inv,mul_comm]

theorem chosenHOrigin (z : MarkParam I J → K) (w : Fin 3 → MvPowerSeries (Fin d) K)
    (i : I) {x y b : ℕ → K} (jet : HJet x y b (σ g₂))
    (hx : MvPowerSeries.constantCoeff (w 1) = x 0)
    (hy : MvPowerSeries.constantCoeff (w 2) = y 0)
    (hb : MvPowerSeries.constantCoeff (w 0) = b 0) :
    MvPowerSeries.constantCoeff (chosenPhysicalH σ g₂ z w i) =
      hValue (hJetKernel x (b 0)) (z (.inl (.inl (i,0)))) := by
  let q := z (.inl (.inl (i,0)))
  let f := fun n : ℕ => PowerSeries.coeff n (hJetKernel x (b 0)) * q^n
  have hs : ∑' n, f (n+1) = ∑' n, f n := by
    by_cases hh : Summable f
    · rw [hh.tsum_eq_zero_add,show f 0 = 0 by simp [f],zero_add]
    · rw [tsum_eq_zero_of_not_summable hh,tsum_eq_zero_of_not_summable
        (mt (summable_nat_add_iff 1).mp hh)]
  change _ = ∑' n, f n
  rw [← hs]
  change (∑' l : ℕ, MvPowerSeries.constantCoeff (MvPowerSeries.C q ^ (l+1) *
    eval₂Hom (MvPowerSeries.C.comp σ) w (psiHKernel g₂ l))) = _
  apply tsum_congr
  intro m
  have ev (p : MvPolynomial (Fin 3) F) :
      MvPowerSeries.constantCoeff (eval₂Hom (MvPowerSeries.C.comp σ) w p) =
        eval₂Hom σ (MvPowerSeries.constantCoeff ∘ w) p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add _ _ h₁ h₂ => simp only [map_add,h₁,h₂]
    | mul_X _ _ h => simp only [map_mul,eval₂Hom_X,h,Function.comp_apply]; rfl
  rw [map_mul,map_pow,MvPowerSeries.constantCoeff_C,ev,chosenHKernelOrigin σ g₂ _ jet hx hy hb]
  exact mul_comm _ _

#print axioms chosenHOrigin
end
end Q484.Signed.Direct

