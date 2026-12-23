import N5CommonBoxProjection
import Q484.Compression.BoxAlphabet

namespace Q484.Tensor
noncomputable section
open Q484.Compression Q484.Smooth
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {X W R V L Label Shift : Type} {N : ℕ}
    [Fintype R] [Fintype X] [Fintype W]
    (T : V → Matrix X X ℂ) (u : L → (R → Fin N) → W → V) (l : Bool → L)
    (box : R → Fin N → Label) (chosen : R → Label)

def n5InnerBoxLetter (b : Bool) :
    Matrix (N5Product X W R (Fin N)) (N5Product X W R (Fin N)) ℂ :=
  let e : (X × W × (R → Fin N)) ≃ N5Product X W R (Fin N) := Equiv.refl _
  let a := (Equiv.prodAssoc X W (R → Fin N)).trans e
  (boxAlphabet N (fun s i => spectatorAction W T (u s i)) (.inr (l b))).submatrix
    a.symm a.symm

theorem n5InnerBoxLetter_preserves (b : Bool) :
    ∀ x ∈ n5CommonBox X W box chosen,
      (n5InnerBoxLetter T u l b).mulVecLin x ∈ n5CommonBox X W box chosen := by
  let e : (X × W × (R → Fin N)) ≃ N5Product X W R (Fin N) := Equiv.refl _
  let blocks := fun p : W × (R → Fin N) => T (u (l b) p.2 p.1)
  have active : n5InnerBoxLetter T u l b =
      (Matrix.blockDiagonal blocks).submatrix e.symm e.symm :=
    box_active e T u (l b)
  intro x hx k i bad
  change (∑ j, n5InnerBoxLetter T u l b i j * x j) = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : i.2 = j.2
  · have hj : box k (j.2.2 k) ≠ chosen k := by
      rw [← h]
      exact bad
    rw [hx k j hj, mul_zero]
  · have hz : n5InnerBoxLetter T u l b i j = 0 := by
      rw [active]
      exact Matrix.blockDiagonal_apply_ne blocks i.1 j.1 h
    rw [hz, zero_mul]

theorem n5TwoBoxCouplings
    (M : R → Shift → Matrix (Fin N) (Fin N) ℂ)
    (zero : ∀ r a i j, box r i ≠ box r j → M r a i j = 0)
    (budget s : ℕ) (count : Fin s → ℕ) (hn : ∀ i, count i ≤ 3 * budget)
    (word : ∀ i, Fin (count i) → List (Bool ⊕ (R × Shift)))
    (weight : ∀ i, Fin (count i) → ℂ)
    (D : Fin s → Module.End ℂ (N5Product X W R (Fin N) → ℂ)) :
    let B := n5CommonBox X W box chosen
    let P := n5BoxProjection X W box chosen
    let coupling := fun b => (n5InnerBoxLetter T u l b).mulVecLin
    let shift := fun r a => (n5Lift X W r (M r a)).mulVecLin
    ∃ hc : ∀ b, ∀ x ∈ B, coupling b x ∈ B,
    P.comp P = P ∧ LinearMap.range P = B ∧
    (∀ x, x ∈ LinearMap.range P ↔ ∀ k i, box k (i.2.2 k) ≠ chosen k → x i = 0) ∧
    (∀ r a, P.comp (shift r a) = (shift r a).comp P) ∧
    ∃ hs : ∀ r a, ∀ x ∈ B, shift r a x ∈ B,
    let main := fun i j => weight i j • boxWord1712 B
      (fun b => restrictBox1720 B (coupling b) (hc b))
      (fun r a => restrictBox1720 B (shift r a) (hs r a)) (word i j)
    let ambient := fun i j => weight i j •
      ((word i j).map (Sum.elim coupling (fun u => shift u.1 u.2))).prod
    ∃ term : ∀ i, Option (Fin (count i)) → (B →ₗ[ℂ] (N5Product X W R (Fin N) → ℂ)),
      (∀ i, term i none = (D i).comp B.subtype) ∧
      (∀ i j, term i (some j) = B.subtype.comp (main i j)) ∧
      (∀ i j, term i (some j) = (ambient i j).comp B.subtype) ∧
      (∀ i, (∑ j, term i j) = (D i).comp B.subtype +
        ∑ j, (ambient i j).comp B.subtype) ∧
      (∀ i (x : B), (∑ j, term i j) x = D i (B.subtype x) +
        ∑ j, weight i j •
          ((word i j).map (Sum.elim coupling (fun u => shift u.1 u.2))).prod (B.subtype x)) ∧
      (∀ i, count i = 0 → (∑ j, term i j) = (D i).comp B.subtype) ∧
      (∀ i, Fintype.card (Option (Fin (count i))) ≤ 3 * budget + 1) ∧
      Fintype.card ((i : Fin s) → Option (Fin (count i))) ≤ (3 * budget + 1)^s := by
  intro B P coupling shift
  have hc : ∀ b, ∀ x ∈ B, coupling b x ∈ B :=
    n5InnerBoxLetter_preserves T u l box chosen
  exact ⟨hc, n5CommonBoxStation X W box chosen M zero coupling hc budget s count hn word weight D⟩

#print axioms n5InnerBoxLetter_preserves
#print axioms n5TwoBoxCouplings
end
end Q484.Tensor
