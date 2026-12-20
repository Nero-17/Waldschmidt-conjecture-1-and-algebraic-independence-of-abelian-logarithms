import Q484.SignedFull.DirectPsiManyPhysicalGenerators
import Q484.SignedFull.DirectPsiManyTotalChartSum
import Q484.SignedFull.DirectPsiManyCorrectionMap
import Q484.HeightFull.ChosenActualReceived
import Q484.HeightFull.ChosenActualSmall
import Q484.HeightFull.ChosenActualBound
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

theorem chosenManyActualConvergence (e : Fin d ≃ Col I J) {L : PsiAxis I → Type} (axis : Sigma L ≃ J)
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
    let v := fun j s => shearMatrix row col z s (e j)
    ∀ (p : MvPolynomial (Unit × P L) F) (k : Fin d → ℕ),
      let T := psiManyChartSeries (fun i => g₂ (.inl i)) n row col S axis p
      HasSum (fun h => eval₂Hom σ z ((chosenPsiSeries e row col (chosenManyGeneratorField (n:F) g₂)
        x (chosenTotalTerms T) (chosenTotalCoeff T) chosenTotalIndex k).layer c h))
        (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
          (eval₂Hom (MvPowerSeries.C.comp σ) (chosenManyActualReceived x σ n g₂ v z c row col S y)
            (psiChartPoly axis p))) := by
  intro v
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hw (i : I) := chosenActualMove x σ n (g₂ (.inl i)) v z c p i (X₀ i) (Y₀ i) (b i)
    (jet i) (hx i) (hy i) (hb i) (hg i) (hz i) (hstart i) y (hend i)
  have hW (i : I) := chosenActualBound x σ n (g₂ (.inl i)) v z c p i (X₀ i) (Y₀ i) (b i)
    (jet i) (hx i) (hy i) (hb i) (hg i) (hz i) (hstart i)
  let φ := chosenManyActualMap x σ n g₂ v z c
  let w := fun i => chosenActualMoving σ n (g₂ (.inl i)) v z y i
  have hm (i : I) (s : Fin 3) : chosenTotalSums
      (PowerSeries.map φ (directPsiShift n (g₂ (.inl i)) i s)) (w i s) := by
    unfold φ
    rw [chosenManyShiftMap]
    exact hw i s
  have he : (MvPowerSeries.C : K →+* MvPowerSeries (Fin d) K).comp σ = φ.comp (C.comp C) := by
    apply RingHom.ext
    intro a
    exact (chosenManyActualMap_C x σ n g₂ v z c a).symm
  intro f k
  rw [he]
  refine chosenManyTotalChartSum e row col n g₂ x c σ z S axis w
    (fun j sign => chosenActualCorrection x σ n (g₂ (.inl (row j))) v z c col j
      (S (row j)) sign (w (row j)))
    (fun j => (w (row j) 1 - MvPowerSeries.C (σ (c (col j)))⁻¹)⁻¹) hm ?_ ?_ f k
  · intro j sign
    change chosenTotalSums (PowerSeries.map (chosenManyActualMap x σ n g₂ v z c)
      (psiCorrection (g₂ (.inl (row j))) n row col (S (row j)) j sign)) _
    rw [chosenManyCorrectionMap x σ n g₂ v z c row col S j sign]
    exact chosenActualSmall x σ n (g₂ (.inl (row j))) v z c row col j p B (S (row j)) sign
      (w (row j)) (hkernel _) (hq _) hscalar (ht j) (hS _ sign) (hw _) (hW _)
  · intro j
    refine psiInverse_total _ _ φ (chosenManyActualMap_inv x σ n g₂ v z c (col j))
      (hm (row j) 1) (by positivity : 0 < (p:ℝ)^6) ?_ (hc _).1 (hc _).2
    unfold φ
    rw [chosenManyShiftMap]
    exact hW _ 1
#print axioms chosenManyActualConvergence
end
end Q484.Signed.Direct
