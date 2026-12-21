import Q484.Main.SectionOne
import Q484.Spectral.SJPlaneUnit23
import Q484.Spectral.SJActualInjective23

namespace Q484.Main
open Q484.Spectral Q484.Tensor Q484.OneEquation Q484.Geometry Q484.Rank Real
open Q484.Crystal.NeroFirstCopy
open scoped Classical CategoryTheory.MonObj
set_option maxHeartbeats 2600000

theorem eq4_basis_from_flat_cost (refs : ClassicalReferences)
    (source : n7PositiveExtension)
    (boundary : sjATG71N7 n6CompleteTargets)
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
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety K) (E : VectorExtension A) (hu : E.universal) :
    basisLogarithmsAt K p L A E := by
  have plane : SJPlaneN7 F.cost :=
    sjPlanePrice23 F positive collapse move (sjPlaneUnit23 F pair)
  obtain ⟨flux, cost, ord⟩ :=
    firstSpectrumActualInjective23 source boundary ⟨F.cost, plane⟩
  exact theorem_one refs ordinaryTargets (fun _ h => h.1) (fun _ h => h.2)
    flux (probeEuclideanTarget cost) ord id (fun _ _ => rfl) K p L hd A E hu

end Q484.Main
