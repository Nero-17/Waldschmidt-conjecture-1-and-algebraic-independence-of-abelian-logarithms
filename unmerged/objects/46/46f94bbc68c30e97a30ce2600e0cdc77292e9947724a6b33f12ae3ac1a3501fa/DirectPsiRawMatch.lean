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
namespace Q484.Signed.Direct
open Q484.HeightDisk Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal MvPolynomial
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [CompleteSpace K] [IsUltrametricDist K]
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : F)
    (u : Fin d → Col I J → K) (z : MarkParam I J → K) (c : I → F)
    (row col : J → I) (S : PowerSeries F) (y : I → Fin 3 → K)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1500000

variable [Fintype I] [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    [Nonempty (MarkParam I J)]

theorem directPsiRawChartSum (e : Fin d ≃ Col I J) {L : PsiAxis I → Type} (axis : Sigma L ≃ J)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K] (B : ℕ)
    (hc : ∀ i, ‖σ (c i)‖ * (p:ℝ)^6 < 1 ∧ σ (c i) ≠ 0)
    (hkernel : ∀ i m, ‖σ ((psiHKernel g₂ i).coeff m)‖ ≤ ((p:ℝ)^(B+1))^(i+1))
    (hq : ∀ i, ‖z (.inl (.inl (i,0)))‖ ≤ ((p:ℝ)^(B+15))⁻¹)
    (hscalar : ‖σ (x (.inl ()))‖ ≤ 1)
    (ht : ∀ j, ‖(n:K) * z (.inl (.inr j))‖ ≤ ((p:ℝ)^6)⁻¹)
    (hS : ∀ sign : Bool, UnitBound ((p:ℝ)^5) (PowerSeries.map σ (if sign then S else S⁻¹)))
    (X₀ Y₀ b : I → ℕ → K) (jet : ∀ i, HJet (X₀ i) (Y₀ i) (b i) (σ g₂))
    (hx : ∀ i, ‖X₀ i 0‖ ≤ (p:ℝ)^3) (hy : ∀ i, ‖Y₀ i 0‖ ≤ ((p:ℝ)^3)^2)
    (hb : ∀ i, ‖b i 0‖ ≤ (p:ℝ)^3) (hg : ‖σ g₂ / 2‖ ≤ ((p:ℝ)^3)^3)
    (hz : ∀ i a, ‖chosenShiftBase x σ n z i a‖ ≤ ((p:ℝ)^6)⁻¹)
    (hstart : ∀ i r, σ (x (directPsiAxis i r)) = ![b i 0,X₀ i 0,Y₀ i 0] r)
    (hend : ∀ i, y i = let t := chosenShiftBase x σ n z i
      ![jetShift (X₀ i) (t 0) 0,jetShift (Y₀ i) (t 0) 0,jetShiftB (b i) (t 0) (t 1) 0])
    (raw : Unit × P L → (Fin d → ℕ) → F)
    (hraw : ∀ i k, σ (raw i k) = MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
      (chosenChartCoordinates axis (chosenPhysicalGenerators x σ n g₂ z c row col S y e) i)) :
    ∀ (p : MvPolynomial (Unit × P L) F) (k : Fin d → ℕ),
      let T := psiChartSeries g₂ n row col S axis p
      HasSum (fun h => eval₂Hom σ z ((chosenPsiSeries e row col (chosenGeneratorField (n:F) g₂)
        x (chosenTotalTerms T) (chosenTotalCoeff T) chosenTotalIndex k).layer c h))
        (σ (Q484.Local.letterCoeff p raw k)) := by
  intro f k T
  rw [directPsiRawMatch σ f raw _ hraw k]
  exact chosenPhysicalChartSum x σ n g₂ z c row col S y e axis p B hc hkernel hq hscalar
    ht hS X₀ Y₀ b jet hx hy hb hg hz hstart hend f k

#print axioms directPsiRawChartSum
end
end Q484.Signed.Direct
