import JQShiftMarkedIncidence
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local

/-- Manuscript line 920. Count each sample once even when several factors
or position subsets fail. The geometric incidence estimate and torsion
parametrization are inputs. No independence across factors is required. -/
theorem fw_marked_incidence_union_pow {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (g : ℕ) (hg : 0 < g)
    (Z : Set (incidencePower (Fin (g + 1)) A.variety).left)
    (h : ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Fin (g + 1) → (Over.mk s ⟶ A.variety),
      ∃ T : Finset (Fin (g + 1) → (Over.mk s ⟶ A.variety)),
        (∀ u : Fin (g + 1) → (Over.mk s ⟶ A.variety), u ∈ T ↔
          (∀ i, u i ^ N = b i ^ N) ∧
          (Pi.lift u).left (⊥ : PrimeSpectrum L) ∈ Z) ∧
        T.card ≤ C * N ^ (2 * (g + (g + 1) * (g - 1)))) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ (draws n : ℕ) (Grid Row : Type)
      [Fintype Grid] [Fintype Row] (v : Row ≃ (Fin (n+1) → Grid))
      (shift : Grid → (Over.mk s ⟶ A.variety)),
      Function.Injective shift → (∀ x, shift x ^ N = 1) →
      Fintype.card Grid = N ^ (2*g) →
      ∀ b : Fin (n+1) → Fin draws → (Over.mk s ⟶ A.variety),
        (Finset.univ.filter (fun x : Fin draws → Row =>
          ∃ i : Fin (n+1), ∃ t : ShiftSubsetTest draws (g+1),
            (Pi.lift (fun j => shift (v (x (shiftSubsetIndex t j)) i) *
              b i (shiftSubsetIndex t j))).left (⊥ : PrimeSpectrum L) ∈ Z)).card *
          N^2 ≤ (n+1) * draws^(g+1) * C * Fintype.card (Fin draws → Row) := by
  obtain ⟨C, hC⟩ := fw_marked_factor_incidence A s g hg Z h
  refine ⟨C, ?_⟩
  intro N hN draws n Grid Row _ _ v shift hi ht hc b
  let bad := fun p : Fin (n+1) × ShiftSubsetTest draws (g+1) =>
    Finset.univ.filter (fun x : Fin draws → Row =>
      (Pi.lift (fun j => shift (v (x (shiftSubsetIndex p.2 j)) p.1) *
        b p.1 (shiftSubsetIndex p.2 j))).left (⊥ : PrimeSpectrum L) ∈ Z)
  refine le_trans (b := (Finset.univ.biUnion bad).card * N^2) ?_ ?_
  · apply Nat.mul_le_mul_right
    apply Finset.card_le_card
    intro x hx
    obtain ⟨_, i, t, ht⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr ⟨(i,t), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  · refine (Nat.mul_le_mul_right (N^2) (show (Finset.univ.biUnion bad).card ≤ ∑ p, (bad p).card from Finset.card_biUnion_le)).trans ?_
    refine (hC N hN draws n Grid Row v shift hi ht hc b).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.choose_le_pow draws (g+1))))

end Q484.Local
