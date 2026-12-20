import Q484.HeightGrid.JetTransport
import Q484.Criterion.JetCoefficients
namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion MvPolynomial
variable {I J F K : Type} [Field F] [CharZero F] [Field K] [CharZero K]
  {L : ℕ} (i : MarkParam I J → Fin L)

theorem direction_grid_map (σ : K →+* F) (p : MvPolynomial (MarkParam I J) ℚ) :
    eval (fun j => gridNode F (i j)) (map (algebraMap ℚ F) p) =
    σ (aeval (fun j => gridNode K (i j)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp, map_X, eval_X, aeval_X]
    simp [gridNode]

theorem direction_grid_complex (σ : K →+* ℂ) (a : MarkIndex I J → ℤ)
    (p : MvPolynomial (MarkParam I J) ℚ) :
    σ (aeval (fun j => gridNode K (i j)) p) = aeval (fullPoint a (some i)) p := by
  rw [← direction_grid_map i σ p]
  change eval (fun j => gridNode ℂ (i j)) (map (algebraMap ℚ ℂ) p) =
    aeval (fun j => gridNode ℂ (i j)) p
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp [hp]

#print axioms direction_grid_complex
end Q484.HeightGrid
