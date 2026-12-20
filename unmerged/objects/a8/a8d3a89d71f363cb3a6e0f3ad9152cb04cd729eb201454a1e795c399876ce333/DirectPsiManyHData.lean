import Q484.HeightFull.ChosenHSummable
import Q484.HeightFull.ChosenTorusDeriv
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

variable [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
theorem chosenManyPhysicalHData (e : Fin d ≃ Col I J) (j : J)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K] (B : ℕ)
    (hkernel : ∀ a : I, ∀ i m, ‖σ ((psiHKernel (g₂ (.inl a)) i).coeff m)‖ ≤ ((p:ℝ)^(B+1))^(i+1))
    (hq : ∀ i, ‖z (.inl (.inl (i,0)))‖ ≤ ((p:ℝ)^(B+15))⁻¹)
    (hscalar : ‖σ (x (.inl ()))‖ ≤ 1)
    (ht : ∀ j, ‖(n:K) * z (.inl (.inr j))‖ ≤ ((p:ℝ)^6)⁻¹)
    (X₀ Y₀ b : I → ℕ → K) (jet : ∀ i, HJet (X₀ i) (Y₀ i) (b i) (σ (g₂ (.inl i))))
    (hx : ∀ i, ‖X₀ i 0‖ ≤ (p:ℝ)^3) (hy : ∀ i, ‖Y₀ i 0‖ ≤ ((p:ℝ)^3)^2)
    (hb : ∀ i, ‖b i 0‖ ≤ (p:ℝ)^3) (hg : ∀ i : I, ‖σ (g₂ (.inl i)) / 2‖ ≤ ((p:ℝ)^3)^3)
    (hz : ∀ i a, ‖chosenShiftBase x σ n z i a‖ ≤ ((p:ℝ)^6)⁻¹)
    (hstart : ∀ i r, σ (x (directPsiAxis i r)) = ![b i 0,X₀ i 0,Y₀ i 0] r)
    (hend : ∀ i, y i = let t := chosenShiftBase x σ n z i
      ![jetShift (X₀ i) (t 0) 0,jetShift (Y₀ i) (t 0) 0,jetShiftB (b i) (t 0) (t 1) 0]) :
    let w := chosenPhysicalMoving σ n (g₂ (.inl (row j))) y e (row j)
    let E := MvPolynomial.eval₂Hom (MvPowerSeries.C.comp σ) w
    let q := z (.inl (.inl (col j,0)))
    ‖MvPowerSeries.constantCoeff (chosenPhysicalCenterLog x σ n z row col e j +
      chosenPhysicalH σ (g₂ (.inl (row j))) z w (col j))‖ ≤ ((p:ℝ)^2)⁻¹ ∧
    ∀ k, Summable (fun m : ℕ => MvPowerSeries.coeff k (MvPowerSeries.C q ^ (m+1) * E (psiHKernel (g₂ (.inl (row j))) m))) := by
  intro w E q
  let c : I → F := fun _ => 0
  let v := fun j s => shearMatrix row col z s (e j)
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hw (i : I) := chosenActualMove x σ n (g₂ (.inl i)) v z c p i (X₀ i) (Y₀ i) (b i)
    (jet i) (hx i) (hy i) (hb i) (hg i) (hz i) (hstart i) y (hend i)
  have hW (i : I) := chosenActualBound x σ n (g₂ (.inl i)) v z c p i (X₀ i) (Y₀ i) (b i)
    (jet i) (hx i) (hy i) (hb i) (hg i) (hz i) (hstart i)
  have hs := chosenHSummable x σ n (g₂ (.inl (row j))) v z c row col j p B
    (chosenActualMoving σ n (g₂ (.inl (row j))) v z y (row j)) (hkernel (row j)) (hq _) hscalar (ht j) (hw (row j)) (hW (row j))
  have ha := chosenActualConstant x σ n (g₂ (.inl (row j))) v z c row col j p B
    (chosenActualMoving σ n (g₂ (.inl (row j))) v z y (row j)) (hkernel (row j)) (hq _) hscalar (ht j) (hw (row j)) (hW (row j))
  have h := chosenCenterLog_eq x σ n (g₂ (.inl (row j))) z c row col e j
  unfold v at hs ha
  rw [chosenMovingPhysical] at hs ha
  rw [chosenPhysicalH_eq] at ha
  refine ⟨?_,hs⟩
  unfold w
  rw [← h,add_assoc,map_add]
  simp only [map_sum,map_mul,MvPowerSeries.constantCoeff_X,mul_zero,Finset.sum_const_zero,zero_add]
  exact ha
#print axioms chosenManyPhysicalHData
end
end Q484.Signed.Direct

