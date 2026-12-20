import Q484.JointCrystal.ManyNodeSplitUnit
import Q484.HeightComplex.FrameManyGrid

namespace Q484.Height
open Q484.Crystal Q484.JointCrystal ComplexFactor MarkedProjection
open scoped Classical Matrix

theorem chainNodeInverse {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d : ℕ}
    (f : Col I (PairIndex I) ≃ Fin d)
    (E₀ : I ⊕ (Bool × Fin 2) → EllipticChart (Labels (upperMarks (I := I))))
    (Ω₀ Ω₁ : Matrix (Fin 2) (Fin 2) ℂ) (βbase : I → Fin 2 → ℂ) (γ₀ : PairIndex I → ℂ)
    (h₀ : Ω₀.det = modeTau) (hΩ : Ω₁.det = modeTau) (k : ℕ) :
    let M := manyNodeSplitBasis f Ω₀ Ω₁ βbase γ₀
      (manyNodeFrameCross (fun i j => (E₀ i).ζ ((E₀ i).q i j)) (fun i j => (E₀ i).q i j))
    ∃ A : Fin k → Matrix (Fin d) (Fin d) ℂ, (∀ a, A a * M = 1) ∧
      ∃ B : ℝ, 1 ≤ B ∧ (∀ i j, ‖M i j‖ ≤ B) ∧ ∀ a i j, ‖A a i j‖ ≤ B := by
  intro M
  have hu : IsUnit M.det := manyNodeSplitBasis_unit f Ω₀ Ω₁ βbase γ₀ _ h₀ hΩ
  obtain ⟨C,hC⟩ := (Set.finite_range (fun x : Fin d × Fin d =>
    max ‖M x.1 x.2‖ ‖M⁻¹ x.1 x.2‖)).bddAbove
  have bound (i j : Fin d) : max ‖M i j‖ ‖M⁻¹ i j‖ ≤ C := hC ⟨(i,j),rfl⟩
  exact ⟨fun _ => M⁻¹, fun _ => Matrix.nonsing_inv_mul M hu, max 1 C, le_max_left _ _,
    fun i j => (le_max_left _ _).trans ((bound i j).trans (le_max_right _ _)),
    fun _ i j => (le_max_right _ _).trans ((bound i j).trans (le_max_right _ _))⟩
#print axioms chainNodeInverse
end Q484.Height
