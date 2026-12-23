import JMapBridgeN6ChartDerivativeOscillation
import JMapBridgeN6CellOverlapEnergy

namespace Q484.PackSeven
open MeasureTheory Filter
open scoped Classical

/- N6Kodaira 在 n6MomentCellJet 的 reps 处，对弱核中 sample u = 0 的 u
   以实际局部代表 f 和同一组图代入。由采样零值给 zero，光滑代表给 rep、
   agree、center、diff，由局部导数估计给 bound、energy，几何覆盖给 hB、
   overlap。取 β = C * N，原件仍需核对半径条件 δ² * β < 1 及覆盖、行列式。 -/
theorem n6ChartOverlapInputs {X U Y α : Type*} [MeasurableSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype α]
    (μ : Measure X) (Jlp : U →ₗᵢ[ℝ] Lp ℂ 2 μ)
    (cells : α → Set X) (coord : α → X → Y) (base : α → X)
    (B : α → Set X) (hB : ∀ i, MeasurableSet (B i)) (N : ℕ)
    (overlap : ∀ᵐ x ∂μ, (Finset.univ.filter (fun i => x ∈ B i)).card ≤ N)
    (u : U) (f : X → ℂ) (rep : f =ᵐ[μ] ⇑(Jlp u))
    (zero : ∀ i, f (base i) = 0)
    (D : α → Set Y) (conv : ∀ i, Convex ℝ (D i))
    (hp : ∀ i, coord i (base i) ∈ D i)
    (maps : ∀ i, Set.MapsTo (coord i) (cells i) (D i))
    (g : α → Y → ℂ) (agree : ∀ i, ∀ x ∈ cells i, f x = g i (coord i x))
    (center : ∀ i, f (base i) = g i (coord i (base i)))
    (K : α → ℝ) (hK : ∀ i, 0 ≤ K i)
    (diff : ∀ i, ∀ y ∈ D i, DifferentiableAt ℝ (g i) y)
    (bound : ∀ i, ∀ y ∈ D i, ‖fderiv ℝ (g i) y‖ ≤ K i)
    (C : ℝ) (hC : 0 ≤ C)
    (energy : ∀ i, μ.real (cells i) * (K i)^2 ≤
      C * (∫ x in B i, ‖Jlp u x‖^2 ∂μ)) :
    ∃ (f : X → ℂ) (K : α → ℝ),
      (∀ i, f (base i) = 0) ∧ (f =ᵐ[μ] ⇑(Jlp u)) ∧ (∀ i, 0 ≤ K i) ∧
      (∀ i, ∀ x ∈ cells i, ‖f x - f (base i)‖ ≤ K i * dist (coord i x) (coord i (base i))) ∧
      ∑ i, μ.real (cells i) * (K i)^2 ≤ (C * (N : ℝ)) * ‖u‖^2 := by
  refine ⟨f,K,zero,rep,hK,?_,?_⟩
  · intro i
    exact n6ChartDerivativeOscillation (coord i) (cells i) (base i) (D i)
      (conv i) (hp i) (maps i) f (g i) (agree i) (center i) (K i) (hK i)
      (diff i) (bound i)
  · calc
      _ ≤ ∑ i, C * (∫ x in B i, ‖Jlp u x‖^2 ∂μ) :=
        Finset.sum_le_sum fun i _ => energy i
      _ = C * (∑ i, ∫ x in B i, ‖Jlp u x‖^2 ∂μ) := (Finset.mul_sum _ _ _).symm
      _ ≤ C * ((N : ℝ) * ‖u‖^2) :=
        mul_le_mul_of_nonneg_left (n6CellOverlapEnergy μ Jlp B hB N overlap u) hC
      _ = _ := (mul_assoc _ _ _).symm

#print axioms n6ChartOverlapInputs
end Q484.PackSeven
