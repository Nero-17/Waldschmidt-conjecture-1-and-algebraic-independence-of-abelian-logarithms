import N50_Cells
import Q484.Spectral.LatticeBoundaryBits
namespace Q484.Spectral
open Real
open scoped Classical
attribute [local instance] FixedPorts.positive

theorem n50_boundary {r : ℕ} {J : Type} [Fintype J]
    (sites : J → Finset (Fin r)) (m : J → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, 0 < R → ∀ P : J → FixedPorts r R,
      (∀ a, (P a).sites = sites a) → (∀ a, (P a).m = m a) →
      (∑ y : ↥(latticeLocations P), log (Fintype.card (latticeBoundaryAlphabet P y)) / log 2) ≤
        C * ((Fintype.card (LatticeCell r R) / R : ℕ) : ℝ) := by
  refine ⟨∑ a, ((sites a).card : ℝ) * r * m a, Finset.sum_nonneg (fun _ _ => by positivity), ?_⟩
  intro R hR P hs hm
  rw [(n50_counts r R hR).2, Nat.cast_pow]
  simpa only [hs,hm] using latticeBoundaryBits P

theorem n50_boundary_empty {r R : ℕ} {J : Type} [Fintype J] [IsEmpty J]
    (P : J → FixedPorts r R) :
    (∑ y : ↥(latticeLocations P), log (Fintype.card (latticeBoundaryAlphabet P y)) / log 2) = 0 := by
  apply Finset.sum_eq_zero
  intro y _
  have hu : Unique (latticeBoundaryAlphabet P y) :=
    { default := fun a => isEmptyElim a
      uniq := fun x => by funext a; exact isEmptyElim a }
  rw [Fintype.card_unique, Nat.cast_one, Real.log_one, zero_div]
end Q484.Spectral
