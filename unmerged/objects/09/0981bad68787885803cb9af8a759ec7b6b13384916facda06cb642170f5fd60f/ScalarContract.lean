import Q484.HeightFull.ReceiveChart
import Q484.HeightGrid.SeriesDenom
import Q484.SignedFull.RightSlice

namespace Q484.HeightGrid
open Q484.Crystal Q484.Height Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
noncomputable section
variable {I J F : Type} [Field F]

def scalarEmptySeries (I J F : Type) [Field F] : MarkSeries I J F Empty where
  terms := fun _ => ∅
  jet := fun _ e => Empty.elim e
  index := fun _ e => Empty.elim e

theorem scalarEmptyCut (c : I → F) (cut : ℕ) :
    jetCut ((scalarEmptySeries I J F).layer c) cut = 0 := by
  simp [jetCut, MarkSeries.layer, scalarEmptySeries, markedLayer]

theorem scalarEmptyIntegral [NumberField F] (c : I → F) (base N factor cut degree jet : ℕ) :
    (scalarEmptySeries I J F).integralTerms c base N factor cut degree jet := by
  intro h _ b
  exact Empty.elim b

theorem scalarEmptyDegree (h jet : ℕ) :
    ∀ b ∈ (scalarEmptySeries I J F).terms h,
      ((scalarEmptySeries I J F).jet h b).totalDegree ≤ jet := by
  intro b
  exact Empty.elim b

variable [CharZero F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)
    (D : MvPolynomial (MarkParam I J) F)

theorem scalarChartWords (w : Word I J r) :
    chartWords r id D 0 w = if w = (fun _ => .scalar) then D else 0 := by
  simp [chartWords, rename_id]

theorem scalarChartSame :
    chartWords r id D (chartWords r id D 0) = chartWords r id D 0 := by
  apply chartWords_same
  simp only [scalarChartWords, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [pureCoordinates, direction, rawFrame, rename_id]

theorem scalarContractTrue (row col : J → I) (f : MvPolynomial (MarkIndex I J) ℚ)
    (a : MarkIndex I J → ℤ) {K : Type} [NormedField K] [CharZero K]
    (σ : F →ₐ[ℚ] K) (z : MarkParam I J → K) (hf : aeval (projectMarks z) f = 0) :
    eval z (MvPolynomial.map σ.toRingHom (contract row col r f a (chartWords r id D 0))) =
      eval z (MvPolynomial.map σ.toRingHom D) := by
  rw [contract_true row col r f a σ z hf]
  exact (chartWords_eval r σ.toRingHom z id D 0).symm

theorem scalarSite (row col : J → I) (a : MarkIndex I J → ℤ)
    (σ : F →ₐ[ℚ] ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (hτ : U.det ≠ 0) {L : ℕ} (x : MarkParam I J → Fin L) (y : MarkPower I J r) :
    correctedSite row col r a σ U n hn Ω hτ x (chartWords r id D 0) y =
      σ (eval (fun i => gridNode F (x i)) D) *
      tensorAction (2*r) (U.det⁻¹ • (markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ)⁻¹)
        y (fun _ => .scalar) := by
  unfold correctedSite
  rw [Finset.sum_eq_single_of_mem (fun _ => .scalar) (Finset.mem_univ _)]
  · simp [scalarChartWords]
  · intro w _ hw
    simp [scalarChartWords, hw]

theorem scalarDirectionEndpoint {X Y : Type} (out : Matrix Y X F) :
    directionEndpoint (I := I) (J := J) r
      (fun w => if w = (fun _ => .scalar) then out else 0) = out := by
  unfold directionEndpoint
  rw [Finset.sum_eq_single_of_mem (fun _ => .scalar) (Finset.mem_univ _)]
  · simp [pureCoordinates, direction, rawFrame, rename_id]
  · intro w _ hw
    simp [hw]

#print axioms scalarContractTrue
#print axioms scalarSite
end
end Q484.HeightGrid

