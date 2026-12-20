import Q484.HeightFull.ChosenPhysicalConvergence
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal MvPolynomial
noncomputable section
variable {I J F R : Type} [Field F] [CommRing R] {L : PsiAxis I → Type}

def chosenChartCoordinates (axis : Sigma L ≃ J) (g : PsiGenerator I J → R) :
    Unit × P L → R
  | (_, none) => 1
  | (_, some (.inl _)) => g (.inl (.inl ()))
  | (_, some (.inr (.inl ir))) => g (.inl (.inr (.inl ir)))
  | (_, some (.inr (.inr (j,r)))) =>
      ![g (.inr (axis j)),g (.inl (.inr (.inr (axis j,true)))),
        g (.inl (.inr (.inr (axis j,false))))] r

theorem chosenChartCoordinates_eval (σ : F →+* R) (axis : Sigma L ≃ J)
    (g : PsiGenerator I J → R) (p : MvPolynomial (Unit × P L) F) :
    eval₂Hom σ g (psiChartPoly axis p) = eval₂Hom σ (chosenChartCoordinates axis g) p := by
  unfold psiChartPoly
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ ha hb => simp only [map_add,ha,hb]
  | mul_X p j hp =>
    rw [map_mul,aeval_X,map_mul,hp,map_mul]
    congr 1
    rcases j with ⟨_, _ | (_ | (ir | ⟨j,r⟩))⟩
    · simp [psiChartVar,chosenChartCoordinates]
    · simp [psiChartVar,chosenChartCoordinates]
    · simp [psiChartVar,chosenChartCoordinates]
    · fin_cases r <;> simp [psiChartVar,chosenChartCoordinates]
#print axioms chosenChartCoordinates_eval
end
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

theorem chosenPhysicalChartSum (e : Fin d ≃ Col I J) {L : PsiAxis I → Type} (axis : Sigma L ≃ J)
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
      ![jetShift (X₀ i) (t 0) 0,jetShift (Y₀ i) (t 0) 0,jetShiftB (b i) (t 0) (t 1) 0]) :
    ∀ (p : MvPolynomial (Unit × P L) F) (k : Fin d → ℕ),
      let T := psiChartSeries g₂ n row col S axis p
      HasSum (fun h => eval₂Hom σ z ((chosenPsiSeries e row col (chosenGeneratorField (n:F) g₂)
        x (chosenTotalTerms T) (chosenTotalCoeff T) chosenTotalIndex k).layer c h))
        (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
          (eval₂Hom (MvPowerSeries.C.comp σ) (chosenChartCoordinates axis (chosenPhysicalGenerators x σ n g₂ z c row col S y e)) p)) := by
  intro f k
  rw [← chosenChartCoordinates_eval]
  exact chosenPhysicalConvergence x σ n g₂ z c row col S y e axis p B hc hkernel hq hscalar
    ht hS X₀ Y₀ b jet hx hy hb hg hz hstart hend f k
#print axioms chosenPhysicalChartSum
end
end Q484.Signed.Direct
