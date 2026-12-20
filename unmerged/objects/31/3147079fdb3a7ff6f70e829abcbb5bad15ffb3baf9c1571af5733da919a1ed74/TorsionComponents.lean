import Q484.Refs25.Torsion
import Q484.Refs25.TorsionBase
import Q484.Refs25.TorsionProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

/-- The constants for all components are chosen before the level and coset.
    Intersections of components are allowed. -/
theorem fw_component_sum {U : Type*} {d : ℕ} (P : U → Prop)
    (Q : ℕ → U → U → Prop) {Index : Type*} [Fintype Index]
    (S : Index → U → Prop) (a : Index → ℕ)
    (cover : ∀ u, P u ↔ ∃ i, S i u) (dim : ∀ i, a i ≤ d)
    (fw : ∀ i, ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : U, ∃ T : Finset U,
      (∀ u, u ∈ T ↔ Q N b u ∧ S i u) ∧ T.card ≤ C * N ^ (2*a i)) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : U, ∃ T : Finset U,
      (∀ u, u ∈ T ↔ Q N b u ∧ P u) ∧ T.card ≤ C * N ^ (2*d) := by
  classical
  choose C hC using fw
  refine ⟨∑ i, C i, fun N hN b => ?_⟩
  choose T hT using fun i => hC i N hN b
  refine ⟨Finset.univ.biUnion T, ?_, ?_⟩
  · intro u
    rw [Finset.mem_biUnion, cover u]
    constructor
    · rintro ⟨i, _, hi⟩
      obtain ⟨hu, hi'⟩ := ((hT i).1 u).mp hi
      exact ⟨hu, i, hi'⟩
    · rintro ⟨hu, i, hi⟩
      exact ⟨i, Finset.mem_univ i, ((hT i).1 u).mpr ⟨hu, hi⟩⟩
  · rw [Finset.sum_mul]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
    intro i _
    exact (hT i).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN
      (Nat.mul_le_mul_left 2 (dim i))))

/- The geometric input is needed only for a single irreducible closed
    subset and its exact dimension. The decomposition and the dimension
    comparison are kept separate from that input. -/
section
variable {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L]
    (baseDim : ∀ (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (d k : ℕ)
      (Z : Set (incidencePower (Fin k) A.variety).left), IsClosed Z →
      topologicalKrullDim Z ≤ d → topologicalKrullDim (fwClosed A s k Z) ≤ d)
    (components : ∀ (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k d : ℕ)
      (Y : Set (fwBase A s k)), IsClosed Y → topologicalKrullDim Y ≤ d →
      ∃ (n : ℕ) (W : Fin n → Set (fwBase A s k)) (a : Fin n → ℕ),
        (∀ x, x ∈ Y ↔ ∃ i, x ∈ W i) ∧
        (∀ i, IsClosed (W i) ∧ IsIrreducible (W i) ∧ topologicalKrullDim (W i) = a i) ∧
        (∀ i, a i ≤ d))
    (fw : ∀ (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)
      (W : Set (fwBase A s k)) (a : ℕ), IsClosed W → IsIrreducible W →
      topologicalKrullDim W = a →
      ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Over.mk s ⟶ incidencePower (Fin k) A.variety,
        ∃ T : Finset (Over.mk s ⟶ incidencePower (Fin k) A.variety),
          (∀ x : Over.mk s ⟶ incidencePower (Fin k) A.variety, x ∈ T ↔
            fwProductPow A s k N x = fwProductPow A s k N b ∧
            fwEval A s k (fwProductEquiv A s k x) ∈ W) ∧
          T.card ≤ C * N ^ (2*a))

include baseDim components fw

theorem fw_cosets_of_components :
    ∀ (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (d k : ℕ),
      ∀ Z : Set (incidencePower (Fin k) A.variety).left,
        IsClosed Z → Z.Nonempty → topologicalKrullDim Z ≤ d →
        ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Fin k → (Over.mk s ⟶ A.variety),
          ∃ T : Finset (Fin k → (Over.mk s ⟶ A.variety)),
            (∀ u : Fin k → (Over.mk s ⟶ A.variety), u ∈ T ↔ (∀ i, u i ^ N = b i ^ N) ∧
              (Pi.lift u).left (⊥ : PrimeSpectrum L) ∈ Z) ∧
            T.card ≤ C * N ^ (2*d) := by
  classical
  intro A s d k Z hz _ hd
  obtain ⟨n, W, a, cover, geom, dim⟩ := components A s k d (fwClosed A s k Z)
    (fwClosed_isClosed A s k Z hz) (baseDim A s d k Z hz hd)
  refine fw_component_sum
    (fun u : Fin k → (Over.mk s ⟶ A.variety) =>
      (Pi.lift u).left (⊥ : PrimeSpectrum L) ∈ Z)
    (fun N b u => ∀ i, u i ^ N = b i ^ N)
    (fun i u => fwEval A s k u ∈ W i) a ?_ dim ?_
  · intro u
    exact (fwEval_mem A s k Z u).symm.trans (cover _)
  · intro i
    obtain ⟨hc, hi, ha⟩ := geom i
    obtain ⟨C, hC⟩ := fw A s k (W i) (a i) hc hi ha
    refine ⟨C, fun N hN b => ?_⟩
    obtain ⟨T, hT, hcard⟩ := hC N hN (Pi.lift b)
    refine ⟨T.image (fwProductEquiv A s k), ?_, Finset.card_image_le.trans hcard⟩
    intro u
    have hu : fwProductEquiv A s k (Pi.lift u) = u :=
      (fwProductEquiv A s k).apply_symm_apply u
    have hm : u ∈ T.image (fwProductEquiv A s k) ↔ Pi.lift u ∈ T := by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, hxu⟩
        have he : x = Pi.lift u := (fwProductEquiv A s k).injective (hxu.trans hu.symm)
        exact he ▸ hx
      · exact fun hx => ⟨_, hx, hu⟩
    rw [hm, hT, hu, fwProductPow_iff A s k N u b]

theorem powerTorsionSource_of_FW_components : powerTorsionSource K L :=
  powerTorsionSource_of_FW_cosets (fw_cosets_of_components baseDim components fw)

end

end Q484.Local
