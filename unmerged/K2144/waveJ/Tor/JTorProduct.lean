import Q484.Refs25.TorsionProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

/-- A cover of just the identity fibre in the geometric product suffices.
    The cover may contain points outside the closed set. -/
theorem powerTorsionSource_of_product_identity_cover
    {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L] [IsAlgClosed L]
    (cover : ∀ (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (d k : ℕ),
      ∀ Z : Set (incidencePower (Fin k) A.variety).left,
        IsClosed Z → Z.Nonempty → topologicalKrullDim Z ≤ d →
        ∃ C : ℕ, ∀ N : ℕ, 0 < N →
          ∃ T : Finset (Over.mk s ⟶ incidencePower (Fin k) A.variety),
            (∀ x : Over.mk s ⟶ incidencePower (Fin k) A.variety,
              fwProductPow A s k N x = Pi.lift (fun _ : Fin k => (1 : Over.mk s ⟶ A.variety)) →
              x.left (⊥ : PrimeSpectrum L) ∈ Z → x ∈ T) ∧
            T.card ≤ C * N ^ (2*d)) :
    powerTorsionSource K L := by
  unfold powerTorsionSource
  intro A s d k Z hz hd
  by_cases h : Z.Nonempty
  · obtain ⟨C, hC⟩ := cover A s d k Z hz h hd
    refine ⟨C, fun N hN => ?_⟩
    obtain ⟨T, hT, hc⟩ := hC N hN
    refine ⟨T.image (fwProductEquiv A s k), ?_, Finset.card_image_le.trans hc⟩
    intro u hu hZ
    refine Finset.mem_image.mpr ⟨Pi.lift u, hT _ ?_ hZ, ?_⟩
    · apply Pi.hom_ext
      intro i
      rw [fwProductPow_proj, Pi.lift_comp_π, Pi.lift_comp_π]
      exact hu i
    · exact (fwProductEquiv A s k).apply_symm_apply u
  · refine ⟨0, fun N _ => ⟨∅, ?_, by simp⟩⟩
    intro u _ hZ
    exact (h ⟨_, hZ⟩).elim

end Q484.Local
