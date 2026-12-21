import JQTowerPerm

namespace Q484.Local
open MvPolynomial

/- Manuscript 2122–2127. The receiver permutation points to the common grid.
   The bound concerns U itself. Bounds on evaluated products require the
   coefficient estimates of groupedCorrection in addition. -/
theorem towerReceiverTransfer {W I F : Type} [Field F] [DecidableEq I]
    (K : W → Type) [∀ w, NormedField (K w)] [∀ w, Algebra F (K w)]
    (U : Matrix I I F) (p : W → Equiv.Perm I) (bad : W → Finset I)
    (R : ℝ) (hU : ∀ w i j, ‖algebraMap F (K w) (U i j)‖ ≤ max 1 R) :
    ∀ w, ((bad w).image (p w).symm).card = (bad w).card ∧
      (∀ i, i ∈ (bad w).image (p w).symm ↔ p w i ∈ bad w) ∧
      ∀ i j, ‖algebraMap F (K w) (waveShear (p w) U i j)‖ ≤ max 1 R := by
  intro w
  refine ⟨Finset.card_image_of_injective _ (p w).symm.injective, ?_, ?_⟩
  · intro i
    constructor
    · intro hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      simpa using hx
    · intro hi
      exact Finset.mem_image.mpr ⟨p w i, hi, (p w).symm_apply_apply i⟩
  · intro i j
    exact hU w (p w i) (p w j)

/- Apply the same U before adding the constant lift. The input bad sets are
   on the common grid. Their cardinal budget is transported without loss. -/
theorem towerReceiverMaskedProduct {W G I D F V S : Type} [Field F]
    [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] [Fintype D]
    (K : W → Type) [∀ w, NormedField (K w)] [∀ w, Algebra F (K w)]
    (t : G → ℕ) (idx : I ≃ Σ g, Fin (t g) × D)
    (raw : S → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) (MvPolynomial V F))
    (U : Matrix I I F) (p : W → Equiv.Perm I) (bad : W → Finset I)
    (R : ℝ) (hU : ∀ w i j, ‖algebraMap F (K w) (U i j)‖ ≤ max 1 R)
    (c : ℕ) (hrank : (1 - U).rank ≤ ∑ _g : G, c * Fintype.card D)
    (n : ℕ) (count : ∀ w, (bad w).card ≤ n) :
    ∀ w, ((bad w).image (p w).symm).card ≤ n ∧
      (∀ i j, ‖algebraMap F (K w) (waveShear (p w) U i j)‖ ≤ max 1 R) ∧
      (1 - waveShear (p w) U).rank ≤ (∑ _g : G, c * Fintype.card D) ∧
      ∀ u i j,
        ((Matrix.of fun a b => if a ∈ (bad w).image (p w).symm then (0 : MvPolynomial V F)
          else waveShear (p w) (sumGrid idx (raw u)) a b) *
          (waveShear (p w) U).map (C : F →+* MvPolynomial V F)) i j =
        if p w i ∈ bad w then 0 else
          (sumGrid idx (raw u) * U.map (C : F →+* MvPolynomial V F)) (p w i) (p w j) := by
  intro w
  obtain ⟨card, mem, norm⟩ := towerReceiverTransfer K U p bad R hU w
  classical
  obtain ⟨rank, prod⟩ := groupedTowerSecondCorrection t idx raw U p
    (fun v => (bad v).image (p v).symm) c hrank w
  refine ⟨card.le.trans (count w), norm, rank, ?_⟩
  intro u i j
  exact (prod u i j).trans (if_congr (mem i) rfl rfl)

#print axioms towerReceiverMaskedProduct
end Q484.Local
