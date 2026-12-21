import Q484.Local.SinglePowerCount

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

/- Fan–Wan, p. 80, immediately before Lemma 19.2 (fw.txt 4867–4872),
   as registered in formal/External.md 104. Apply the fixed-subvariety
   estimate to the power A^k. A closed set of dimension at most d has
   finitely many geometric components of dimensions a ≤ d. Summing their
   bounds works since N^(2*a) ≤ N^(2*d) for N ≥ 1. The structural map s
   is fixed before the constant is chosen. The coset represented by b is
   described by [N]u = [N]b, coordinate by coordinate. The application
   at Q484_Heights_Frobenius.tex 918 needs only the identity coset.
   This lemma specializes the cited input, without proving the geometric
   intersection estimate itself. -/
theorem powerTorsionSource_of_FW_cosets {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L]
    (fw : ∀ (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (d k : ℕ),
      ∀ Z : Set (incidencePower (Fin k) A.variety).left,
        IsClosed Z → Z.Nonempty → topologicalKrullDim Z ≤ d →
        ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Fin k → (Over.mk s ⟶ A.variety),
          ∃ T : Finset (Fin k → (Over.mk s ⟶ A.variety)),
            (∀ u : Fin k → (Over.mk s ⟶ A.variety), u ∈ T ↔ (∀ i, u i ^ N = b i ^ N) ∧
              (Pi.lift u).left (⊥ : PrimeSpectrum L) ∈ Z) ∧
            T.card ≤ C * N ^ (2*d)) :
    powerTorsionSource K L := by
  unfold powerTorsionSource
  intro A s d k Z hz hd
  by_cases h : Z.Nonempty
  · obtain ⟨C, hC⟩ := fw A s d k Z hz h hd
    refine ⟨C, fun N hN => ?_⟩
    obtain ⟨T, hT, hc⟩ := hC N hN (fun _ => 1)
    refine ⟨T, ?_, hc⟩
    intro u hu hZ
    refine (hT u).mpr ⟨?_, hZ⟩
    intro i
    simpa only [one_pow] using hu i
  · refine ⟨0, fun N _ => ⟨∅, ?_, by simp⟩⟩
    intro u _ hZ
    exact (h ⟨_, hZ⟩).elim

end Q484.Local
