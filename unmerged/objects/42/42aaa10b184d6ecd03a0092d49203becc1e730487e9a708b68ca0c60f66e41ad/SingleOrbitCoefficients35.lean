import Q484.SignedFull.SingleOrbitBase33
import Q484.SignedFull.ActualPhaseNode
import Q484.HeightGrid.Coefficients
namespace Q484.CompareFull.Split
open Q484.Quant Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.HeightGrid MvPolynomial

theorem singleOrbitCoefficients35 {I J L₀ L F : Type}
    [Finite I] [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    [Field L₀] [Field L] [Field F] [NumberField L₀] [NumberField L] [NumberField F]
    [Algebra L₀ L] [Algebra L F] [Algebra L₀ F] [IsScalarTower L₀ L F] [IsScalarTower ℚ L F]
    (τ : F →ₐ[ℚ] ℂ) (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    {grid : ℕ} (x : MarkParam I J → Fin grid)
    (U : (L₀ →ₐ[ℚ] ℂ) → Matrix (Fin 2) (Fin 2) ℂ)
    (Ω : (L₀ →ₐ[ℚ] ℂ) → ((ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))) :
    let s := (τ.toRingHom.comp (algebraMap L₀ F)).toRatAlgHom
    ∀ γ : F ≃ₐ[L] F,
      let t := ((orbitEmbedding τ γ).toRingHom.comp (algebraMap L₀ F)).toRatAlgHom
      U t = U s ∧ Ω t = Ω s ∧
      (fun w => orbitEmbedding τ γ (eval (fun j => gridNode F (x j)) (coefficients row col r f a F w))) =
      (fun w => τ (eval (fun j => gridNode F (x j)) (coefficients row col r f a F w))) := by
  intro s γ t
  have h := singleOrbitFrame33 τ U Ω γ
  refine ⟨h.2.1, h.2.2, ?_⟩
  funext w
  have same (P : MvPolynomial (MarkParam I J) ℚ) :
      orbitEmbedding τ γ (eval (fun j => gridNode F (x j)) (MvPolynomial.map (algebraMap ℚ F) P)) =
      τ (eval (fun j => gridNode F (x j)) (MvPolynomial.map (algebraMap ℚ F) P)) := by
    rw [direction_grid_map x (RingHom.id F) P]
    exact (direction_grid_complex x (orbitEmbedding τ γ).toRingHom a P).trans
      (direction_grid_complex x τ.toRingHom a P).symm
  unfold coefficients
  apply same

#print axioms singleOrbitCoefficients35
end Q484.CompareFull.Split
