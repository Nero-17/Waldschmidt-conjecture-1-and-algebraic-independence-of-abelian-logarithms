import Q484.Spectral.SJPlaneUnit23

namespace Q484.Spectral
open Q484.Tensor Real
open scoped Classical
theorem sjPlaneExistsFromFlatCost484
    {Δ : Set (ℝ × ℝ) → ℝ} (F : FlatCost Δ)
    (positive : ∀ A, 0 ≤ Δ A)
    (collapse : ∀ (S : Type) [Fintype S] (y : ℝ × ℝ)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
      V ≠ 0 → F.cost S (fun _ => y) D V = 0)
    (move : ∀ (S : Type) [Fintype S] (x y : S → ℝ × ℝ)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
      F.cost S y D V ≤ F.cost S x D V +
        ∑ i, cartesianLength (x i) (y i) * (log (Fintype.card (D i)) / log 2))
    (pair : ∀ p q : ℝ × ℝ, Δ {p,q} = (cartesianLength p q + cartesianLength q p) / 2)
    : ∃ raw : ProbeGlobalCost, SJPlaneN7 raw :=
  ⟨F.cost, sjPlanePrice23 F positive collapse move (sjPlaneUnit23 F pair)⟩

#print axioms sjPlaneExistsFromFlatCost484
end Q484.Spectral
