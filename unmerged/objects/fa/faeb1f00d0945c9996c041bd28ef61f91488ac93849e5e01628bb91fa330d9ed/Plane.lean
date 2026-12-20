import Q484.Main.SectionOne
import Q484.Spectral.SJPlaneUnit23
import Q484.Spectral.SJActualInjective23

namespace Q484.Main
open Q484.Spectral Q484.Tensor Q484.OneEquation Q484.Geometry Q484.Rank Real
open Q484.Crystal.NeroFirstCopy
open scoped Classical CategoryTheory.MonObj
set_option maxHeartbeats 2600000

theorem planeExistenceFromFlatCost25    {Δ : Set (ℝ × ℝ) → ℝ} (F : FlatCost Δ)
    (positive : ∀ A, 0 ≤ Δ A)
    (collapse : ∀ (S : Type) [Fintype S] (y : ℝ × ℝ)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
      V ≠ 0 → F.cost S (fun _ => y) D V = 0)
    (move : ∀ (S : Type) [Fintype S] (x y : S → ℝ × ℝ)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
      F.cost S y D V ≤ F.cost S x D V +
        ∑ i, cartesianLength (x i) (y i) * (log (Fintype.card (D i)) / log 2))
    (pair : ∀ p q : ℝ × ℝ, Δ {p,q} = (cartesianLength p q + cartesianLength q p) / 2)
    : ∃ raw : ProbeGlobalCost, SJPlaneN7 raw := by
  exact ⟨F.cost, sjPlanePrice23 F positive collapse move (sjPlaneUnit23 F pair)⟩

#print axioms planeExistenceFromFlatCost25
end Q484.Main
