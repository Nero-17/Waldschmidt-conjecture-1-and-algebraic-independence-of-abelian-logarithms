import Q484.HeightFull.MarkedPsiCoeff
import Q484.HeightFull.MarkedWordReceive
namespace Q484.HeightGrid
open Q484.Mixed Q484.Readout Q484.PositiveSection Q484.Crystal MvPolynomial Q484.Smooth
open scoped Classical
set_option maxHeartbeats 2400000
variable {F A I J : Type} [Field F] [Fintype A] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I)
    (W : Col I J → A → MvPolynomial A F)
    (x : A → F) {T : Type} (terms : ℕ → Finset T) (q : ℕ → T → MvPolynomial A F)
    (index : ∀ h, T → Fin h → MarkParam I J) (c : I → F) (cut : ℕ) (k : Fin d → ℕ)

theorem markedPsiReceive {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (σ : F →+* L) (N D E : ℕ)
    (H G X₀ B : ℝ) (hk : (∑ i,k i) ≤ N)
    (hd : ∀ h ≤ cut, ∀ t ∈ terms h, (q h t).totalDegree ≤ D)
    (he : ∀ i j, (W i j).totalDegree ≤ E)
    (hq : ∀ h ≤ cut, ∀ t ∈ terms h, ∀ m, ‖σ ((q h t).coeff m)‖ ≤ Real.exp H)
    (hw : ∀ i j m, ‖σ ((W i j).coeff m)‖ ≤ Real.exp G)
    (hH : 0 ≤ H) (hG : 0 ≤ G) (hx₀ : 0 ≤ X₀)
    (hx : ∀ i, ‖σ (x i)‖ ≤ Real.exp X₀)
    (hB : 1 ≤ B) (hc : ∀ i, ‖σ (c i)‖ ≤ B)
    (m : MarkParam I J →₀ ℕ) :
    ‖σ ((jetCut ((chosenPsiSeries e row col W x terms q index k).layer c) cut).coeff m)‖ ≤
      Real.exp (H + D * X₀ + N * (G + E * X₀ + Real.log p)) * B^cut := by
  apply markedPsiCoeff e row col W σ x terms q index c cut k (Real.exp_pos _).le hB hc
  intro h hh t ht b
  exact markedWordReceive p σ (W ∘ e) (fun _ : Unit => q h t) x N D E H G X₀ hH hG hx₀
    (fun _ => hd h hh t ht) (fun i => he (e i)) (fun _ => hq h hh t ht) (fun i => hw (e i))
    hx () b hk
#print axioms markedPsiReceive
end Q484.HeightGrid
