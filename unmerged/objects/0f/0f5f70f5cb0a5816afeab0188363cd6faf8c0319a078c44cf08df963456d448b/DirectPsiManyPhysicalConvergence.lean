import Q484.SignedFull.DirectPsiManyActualConvergence
import Q484.SignedFull.DirectPsiManyPhysicalGenerators
import Q484.HeightFull.ChosenActualConvergence
import Q484.HeightFull.ChosenActualConstant
import Q484.HeightFull.ChosenPhysicalGenerators
namespace Q484.Signed.Direct
open Q484.HeightDisk Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal MvPolynomial
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [CompleteSpace K] [IsUltrametricDist K]
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : PsiAxis I → F)
    (u : Fin d → Col I J → K) (z : MarkParam I J → K) (c : I → F)
    (row col : J → I) (S : I → PowerSeries F) (y : I → Fin 3 → K)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1500000

variable [Fintype I] [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    [Nonempty (MarkParam I J)]

theorem chosenManyPhysicalConvergence (e : Fin d ≃ Col I J) {L : PsiAxis I → Type} (axis : Sigma L ≃ J)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K] (B : ℕ)
    (hc : ∀ i, ‖σ (c i)‖ * (p:ℝ)^6 < 1 ∧ σ (c i) ≠ 0)
    (hkernel : ∀ a : I, ∀ i m, ‖σ ((psiHKernel (g₂ (.inl a)) i).coeff m)‖ ≤ ((p:ℝ)^(B+1))^(i+1))
    (hq : ∀ i, ‖z (.inl (.inl (i,0)))‖ ≤ ((p:ℝ)^(B+15))⁻¹)
    (hscalar : ‖σ (x (.inl ()))‖ ≤ 1)
    (ht : ∀ j, ‖(n:K) * z (.inl (.inr j))‖ ≤ ((p:ℝ)^6)⁻¹)
    (hS : ∀ i : I, ∀ sign : Bool, UnitBound ((p:ℝ)^5) (PowerSeries.map σ (if sign then S i else (S i)⁻¹)))
    (X₀ Y₀ b : I → ℕ → K) (jet : ∀ i, HJet (X₀ i) (Y₀ i) (b i) (σ (g₂ (.inl i))))
    (hx : ∀ i, ‖X₀ i 0‖ ≤ (p:ℝ)^3) (hy : ∀ i, ‖Y₀ i 0‖ ≤ ((p:ℝ)^3)^2)
    (hb : ∀ i, ‖b i 0‖ ≤ (p:ℝ)^3) (hg : ∀ i : I, ‖σ (g₂ (.inl i)) / 2‖ ≤ ((p:ℝ)^3)^3)
    (hz : ∀ i a, ‖chosenShiftBase x σ n z i a‖ ≤ ((p:ℝ)^6)⁻¹)
    (hstart : ∀ i r, σ (x (directPsiAxis i r)) = ![b i 0,X₀ i 0,Y₀ i 0] r)
    (hend : ∀ i, y i = let t := chosenShiftBase x σ n z i
      ![jetShift (X₀ i) (t 0) 0,jetShift (Y₀ i) (t 0) 0,jetShiftB (b i) (t 0) (t 1) 0]) :
    ∀ (p : MvPolynomial (Unit × P L) F) (k : Fin d → ℕ),
      let T := psiManyChartSeries (fun i => g₂ (.inl i)) n row col S axis p
      HasSum (fun h => eval₂Hom σ z ((chosenPsiSeries e row col (chosenManyGeneratorField (n:F) g₂)
        x (chosenTotalTerms T) (chosenTotalCoeff T) chosenTotalIndex k).layer c h))
        (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
          (eval₂Hom (MvPowerSeries.C.comp σ) (chosenManyPhysicalGenerators x σ n g₂ z c row col S y e)
            (psiChartPoly axis p))) := by
  let v := fun j s => shearMatrix row col z s (e j)
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hw (i : I) := chosenActualMove x σ n (g₂ (.inl i)) v z c p i (X₀ i) (Y₀ i) (b i)
    (jet i) (hx i) (hy i) (hb i) (hg i) (hz i) (hstart i) y (hend i)
  have hW (i : I) := chosenActualBound x σ n (g₂ (.inl i)) v z c p i (X₀ i) (Y₀ i) (b i)
    (jet i) (hx i) (hy i) (hb i) (hg i) (hz i) (hstart i)
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hrm : (p:ℝ)*((p:ℝ)^2)⁻¹ < 1 := by
    rw [← div_eq_mul_inv,div_lt_one (by positivity),pow_two]
    exact lt_mul_self hp1
  have hf (i : ℕ) : ‖((i.factorial : K)⁻¹)‖ ≤ (p:ℝ)^i := by
    rw [norm_inv]
    simpa only [one_div,inv_pow,inv_inv] using
      (one_div_le_one_div_of_le (by positivity) (hJet_factorial p K i) |>.trans_eq (one_div _))
  have he := chosenManyPhysicalGenerators_eq x σ n g₂ z c row col S y e
    (by positivity) hp0.le hrm hf (fun j =>
      chosenActualConstant x σ n (g₂ (.inl (row j))) v z c row col j p B
        (chosenActualMoving σ n (g₂ (.inl (row j))) v z y (row j)) (hkernel (row j)) (hq _) hscalar (ht j)
        (hw _) (hW _))
  intro f k
  rw [← he]
  exact chosenManyActualConvergence x σ n g₂ z c row col S y e axis p B hc hkernel hq hscalar
    ht hS X₀ Y₀ b jet hx hy hb hg hz hstart hend f k
#print axioms chosenManyPhysicalConvergence
end
end Q484.Signed.Direct

