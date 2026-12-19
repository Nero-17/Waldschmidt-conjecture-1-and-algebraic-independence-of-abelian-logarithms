import Q484.Local.SinglePowerCount
import Q484.Local.GeometricCounts

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj Classical

namespace Q484.Unnumbered

/-- Fan–Wan, p.80 before Lemma 19.2, on a power of the fixed variety.
The constant is chosen before both the level and the translate. -/
def torsionTranslateSourceN7 (K L : Type) [Field K] [CharZero K] [Field L]
    [CharZero L] [IsAlgClosed L] : Prop :=
  ∀ (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (d k : ℕ),
    ∀ Z : Set (incidencePower (Fin k) A.variety).left,
      IsClosed Z → topologicalKrullDim Z ≤ d →
      ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ t : Fin k → (Over.mk s ⟶ A.variety),
        ∃ T : Finset (Fin k → (Over.mk s ⟶ A.variety)),
          (∀ u : Fin k → (Over.mk s ⟶ A.variety), (∀ i, u i ^ N = t i ^ N) →
            (Pi.lift u).left (⊥ : PrimeSpectrum L) ∈ Z → u ∈ T) ∧
          T.card ≤ C * N ^ (2*d)

variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]

theorem powerTorsionOfTranslateN7 (fw : torsionTranslateSourceN7 K L) :
    powerTorsionSource K L := by
  intro A s d k Z hZ hd
  obtain ⟨C,hC⟩ := fw A s d k Z hZ hd
  refine ⟨C, fun N hN => ?_⟩
  obtain ⟨T,hT,card⟩ := hC N hN (fun _ => 1)
  exact ⟨T, fun u hu hz => hT u (fun i => (hu i).trans (one_pow N).symm) hz, card⟩

theorem geometricIntersectionOfTranslateN7 (fw : torsionTranslateSourceN7 K L) :
    geometricIntersectionInput K L :=
  geometricCounts (closedTorsion_of_power (powerTorsionOfTranslateN7 fw))

#print axioms geometricIntersectionOfTranslateN7
end Q484.Unnumbered
