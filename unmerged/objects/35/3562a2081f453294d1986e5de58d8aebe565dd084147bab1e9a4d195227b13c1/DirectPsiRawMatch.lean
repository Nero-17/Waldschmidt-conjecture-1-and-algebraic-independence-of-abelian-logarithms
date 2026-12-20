import Q484.HeightFull.ChosenPhysicalChartSum
import Q484.SignedFull.DirectFinalJetConvSeries
import Q484.MixedFull.JetProductSeries
import Q484.Local.WeightedLetterIdentity

namespace Q484.Signed.Direct
open Q484.Local Q484.Mixed MvPolynomial
open scoped Classical
variable {F K V : Type} [Field F] [Field K] {d : ℕ}
set_option maxHeartbeats 2200000

theorem directPsiRawMatch (σ : F →+* K) (p : MvPolynomial V F)
    (a : V → (Fin d → ℕ) → F) (g : V → MvPowerSeries (Fin d) K)
    (ha : ∀ i k, σ (a i k) = MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k) (g i))
    (k : Fin d → ℕ) :
    σ (letterCoeff p a k) = MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
      (eval₂Hom (MvPowerSeries.C.comp σ) g p) := by
  let cf := fun (P : MvPowerSeries (Fin d) K) (j : Fin d → ℕ) =>
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm j) P
  have mul (b c : (Fin d → ℕ) → F) (P Q : MvPowerSeries (Fin d) K)
      (hb : ∀ j, σ (b j) = cf P j) (hc : ∀ j, σ (c j) = cf Q j) (j) :
      σ (Q484.Readout.jetConvolution b c j) = cf (P*Q) j := by
    rw [← jetConvolution_eq_readout]
    exact (show σ (jetConvolution b c j) = jetConvolution (cf P) (cf Q) j by
      simp only [jetConvolution,map_sum,map_mul,hb,hc]).trans (jetConvolution_coeff_mul P Q j)
  have one (j : Fin d → ℕ) : σ (if j = 0 then 1 else 0) = cf 1 j := by
    have he : Finsupp.equivFunOnFinite.symm j = 0 ↔ j = 0 := by
      rw [Equiv.symm_apply_eq]
      rfl
    simp [cf,MvPowerSeries.coeff_one,he,apply_ite σ]
  have pow (i : V) (n : ℕ) (j) : σ (letterPower (a i) n j) = cf (g i ^ n) j := by
    induction n generalizing j with
    | zero => rw [pow_zero]; exact one j
    | succ n ih => rw [pow_succ]; exact mul _ _ _ _ ih (ha i) j
  have prod (m : V →₀ ℕ) (l : List V) (j) :
      σ (letterProduct a m l j) = cf ((l.map fun i => g i ^ m i).prod) j := by
    induction l generalizing j with
    | nil => exact one j
    | cons i l ih =>
      rw [List.map_cons,List.prod_cons]
      exact mul _ _ _ _ (pow i (m i)) ih j
  conv_rhs => rw [p.as_sum,map_sum,map_sum]
  rw [letterCoeff,map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul,prod,eval₂Hom_monomial,RingHom.comp_apply,MvPowerSeries.coeff_C_mul]
  simp [cf,Finsupp.prod]

#print axioms directPsiRawMatch
end Q484.Signed.Direct
