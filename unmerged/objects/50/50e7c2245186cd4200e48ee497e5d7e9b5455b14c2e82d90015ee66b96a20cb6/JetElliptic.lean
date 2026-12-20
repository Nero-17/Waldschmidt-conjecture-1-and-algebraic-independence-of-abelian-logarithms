import Q484.CrystalFull.JetFiniteDirection
namespace Q484.CrystalFull
open MvPowerSeries

abbrev JetCoordinates (ι σ : Type*) := (ι × Fin 3) ⊕ Option (ι × σ × Fin 2)
variable {ι σ K : Type*} [Fintype ι] [Fintype σ] [NormedField K] [CharZero K] [IsUltrametricDist K]

/-- The last slots hold A/2 and the two rows of the moving direction at
each factor. They vary with u and are constant for the invariant derivatives. -/
noncomputable def ellipticJetField (j : σ) (i : JetCoordinates ι σ) :
    MvPolynomial (JetCoordinates ι σ) K :=
  let X := fun (a : ι) (b : Fin 3) => MvPolynomial.X (R := K) (Sum.inl (a,b) : JetCoordinates ι σ)
  let L := fun (a : ι) (b : Fin 2) => MvPolynomial.X (R := K)
    (Sum.inr (some (a,j,b)) : JetCoordinates ι σ)
  match i with
  | .inl (a,0) => X a 1 * L a 0
  | .inl (a,1) => (6 * X a 0 ^ 2 - MvPolynomial.X (.inr none)) * L a 0
  | .inl (a,2) => X a 0 * L a 0 + L a 1
  | .inr _ => 0

theorem ellipticJetRadius {ρ A : ℝ} (hr : 0 < ρ) (ha : 1 ≤ A) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ, δ ≤ 1 ∧
    ∀ g : JetCoordinates ι σ → MvPowerSeries (Option σ) K,
      (∀ j i, pderiv (some j) (g (.inr i)) = 0) →
      (∀ j a, pderiv (some j) (g (.inl (a,0))) =
        g (.inl (a,1)) * g (.inr (some (a,j,0)))) →
      (∀ j a, pderiv (some j) (g (.inl (a,1))) =
        (6*g (.inl (a,0))^2 - g (.inr none)) * g (.inr (some (a,j,0)))) →
      (∀ j a, pderiv (some j) (g (.inl (a,2))) =
        g (.inl (a,0))*g (.inr (some (a,j,0))) + g (.inr (some (a,j,1)))) →
      (∀ i n, ‖coeff (Finsupp.single none n) (g i)‖ * ρ^n ≤ A) →
      ∀ i, (mixedJetRadius ρ δ hr hδ).Bound (g i) A := by
  classical
  obtain ⟨δ,hδ,le,hs⟩ := finite_direction_radius
    (fun j : σ => polynomialField (ellipticJetField (ι := ι) (K := K) j)) hr ha
  refine ⟨δ,hδ,le,fun g hg hx hy hb hn => hs g ?_ hn⟩
  intro j i
  rw [polynomialField_X]
  rcases i with ⟨a,i⟩ | i
  · fin_cases i <;> simp [ellipticJetField,hx,hy,hb]
  · simp [ellipticJetField,hg]

end Q484.CrystalFull
