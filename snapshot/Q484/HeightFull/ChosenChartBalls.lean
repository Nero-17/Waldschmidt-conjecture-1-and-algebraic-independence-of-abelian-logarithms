import Q484.HeightFull.ChosenGeneratorField
import Q484.HeightComplex.DyadicGeometry
namespace Q484.HeightGrid
open Q484.FourierCut Q484.Height Q484.Height.MarkedProjection
open scoped Classical
noncomputable section
variable {I J : Type} {d : ℕ} {K : I ⊕ (Fin 2 ⊕ Fin 2) → Type}
def chosenChart (A : FrameForms K d) (E : EllipticChart K)
    (γ : J → Bool → (Fin d → ℂ) →ₗ[ℂ] ℂ) (p : Fin d → ℂ) : ChosenGenerator I J → ℂ
  | .inl _ => A.chart E p ((),some (.inl ()))
  | .inr (.inl t) => A.chart E p ((),some (.inr (.inl t)))
  | .inr (.inr (j,b)) => Complex.exp (γ j b p)

theorem chosenChartBalls (A : FrameForms K d) (E : EllipticChart K)
    (γ : J → Bool → (Fin d → ℂ) →ₗ[ℂ] ℂ)
    {Ω : Set (Fin d → ℝ)} {η ρ B C : ℝ}
    (hb : generatorBalls (A.chart E) Ω η ρ B)
    (hγ : ∀ j b p, p ∈ dyadicBallUnion Ω η ρ → (γ j b p).re ≤ C) :
    generatorBalls (chosenChart A E γ) Ω η ρ (max B (Real.exp C)) := by
  intro x hx
  obtain ⟨ha,hm⟩ := hb x hx
  constructor
  · rintro (_ | (t | ⟨j,b⟩)) p hp
    · exact ha ((),some (.inl ())) p hp
    · exact ha ((),some (.inr (.inl t))) p hp
    · let f : (Fin d → ℂ) →L[ℂ] ℂ := ⟨γ j b,(γ j b).continuous_of_finiteDimensional⟩
      exact (f.analyticAt p).cexp
  · intro p hp
    rintro (_ | (t | ⟨j,b⟩))
    · exact (hm p hp ((),some (.inl ()))).trans (le_max_left _ _)
    · exact (hm p hp ((),some (.inr (.inl t)))).trans (le_max_left _ _)
    · change ‖Complex.exp (γ j b p)‖ ≤ _
      rw [Complex.norm_exp]
      exact (Real.exp_le_exp.mpr (hγ j b p ⟨x,hx,hp⟩)).trans (le_max_right _ _)
#print axioms chosenChartBalls
end
end Q484.HeightGrid

