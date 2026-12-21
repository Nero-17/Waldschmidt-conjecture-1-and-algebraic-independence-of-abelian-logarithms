import Q484.Katz.Entry77MarkParam
import Q484.CrystalFull.ShiftWindow
namespace Q484.Katz
open Q484.HeightGrid Q484.CrystalFull MvPolynomial
open scoped Classical
noncomputable section
variable {V F K : Type} [Field F] [Field K] {size : ℕ}

def entry77ShiftGrid (idx : Fin 2 × Fin 2 → V) (size : ℕ) (z : V → K) :
    Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j => z (idx (i,j)) + ((if i = j then 2*size else 0 : ℕ) : K)

theorem entry77ShiftGrid_bounds (idx : Fin 2 × Fin 2 → V) (node : V → Fin size) :
    let A := entry77ShiftGrid idx size (fun v => ((node v).val : ℂ))
    A.det ≠ 0 ∧ 3*(size:ℝ)^2 ≤ ‖A.det‖ ∧
    (∀ i j, ‖A i j‖ ≤ 3*(size:ℝ)) ∧ ∀ i j, ‖A⁻¹ i j‖ ≤ 1/(size:ℝ) := by
  cases size with
  | zero => exact Fin.elim0 (node (idx (0,0)))
  | succ D =>
    intro A
    have he : A = shiftWindow (node ∘ idx) := by
      ext i j
      simp only [A, entry77ShiftGrid, shiftWindow, Matrix.of_apply, Function.comp_apply, Nat.cast_add]
    rw [he,Nat.cast_succ]
    exact ⟨shiftWindow_det_ne_zero _,shiftWindow_det _,shiftWindow_entry _,shiftWindow_inv_entry _⟩

def entry77GridOffset (idx : Fin 2 × Fin 2 → V) (size : ℕ) (v : V) : ℕ :=
  if v = idx (0,0) ∨ v = idx (1,1) then 2*size else 0

theorem entry77GridOffset_idx {idx : Fin 2 × Fin 2 → V} (hi : Function.Injective idx)
    (size : ℕ) (i j : Fin 2) :
    entry77GridOffset idx size (idx (i,j)) = if i = j then 2*size else 0 := by
  unfold entry77GridOffset
  simp only [hi.eq_iff]
  fin_cases i <;> fin_cases j <;> simp

def entry77GridTranslate (idx : Fin 2 × Fin 2 → V) (size : ℕ) :
    MvPolynomial V F →+* MvPolynomial V F :=
  eval₂Hom C (fun i => X i + (entry77GridOffset idx size i : MvPolynomial V F))

def entry77GridPreimage (idx : Fin 2 × Fin 2 → V) (size : ℕ) (z : V → K) : V → K :=
  fun i => z i - (entry77GridOffset idx size i : K)

theorem entry77ShiftGrid_cancel (idx : Fin 2 × Fin 2 → V) (size : ℕ) (hi : Function.Injective idx)
    (z : V → K) (B : Matrix (Fin 2) (Fin 2) K) (hz : ∀ i j, z (idx (i,j)) = B i j) :
    entry77ShiftGrid idx size (entry77GridPreimage idx size z) = B := by
  ext i j
  simp only [entry77ShiftGrid, Matrix.of_apply, entry77GridPreimage, entry77GridOffset_idx hi,
    hz, sub_add_cancel]

theorem entry77ShiftGrid_six (size : ℕ) (B : Matrix (Fin 2) (Fin 2) K) :
    entry77ShiftGrid entry77Idx size (entry77GridPreimage entry77Idx size (entry77Pt B)) = B :=
  entry77ShiftGrid_cancel entry77Idx size entry77Idx_injective _ B (fun _ _ => rfl)

theorem entry77GridTranslate_eval (idx : Fin 2 × Fin 2 → V) (size : ℕ)
    (σ : F →+* K) (z : V → K) (P : MvPolynomial V F) :
    eval z (MvPolynomial.map σ (entry77GridTranslate idx size P)) =
      eval (fun i => z i + (entry77GridOffset idx size i : K)) (MvPolynomial.map σ P) := by
  have he : ((eval z).comp (MvPolynomial.map σ)).comp (entry77GridTranslate idx size) =
      (eval (fun i => z i + (entry77GridOffset idx size i : K))).comp (MvPolynomial.map σ) := by
    ext <;> simp [entry77GridTranslate]
  exact DFunLike.congr_fun he P

theorem entry77GridTranslate_target (idx : Fin 2 × Fin 2 → V) (size : ℕ)
    (σ : F →+* K) (z : V → K) (P : MvPolynomial V F) :
    eval (entry77GridPreimage idx size z) (MvPolynomial.map σ (entry77GridTranslate idx size P)) =
      eval z (MvPolynomial.map σ P) := by
  rw [entry77GridTranslate_eval]
  simp [entry77GridPreimage]

theorem entry77GridTranslate_node {idx : Fin 2 × Fin 2 → V} (hi : Function.Injective idx)
    (node : V → Fin size) (σ : F →+* ℂ) :
    let z := fun i => ((node i).val : ℂ) + (entry77GridOffset idx size i : ℂ)
    (∀ i j, z (idx (i,j)) = entry77ShiftGrid idx size (fun v => ((node v).val : ℂ)) i j) ∧
    ∀ P : MvPolynomial V F,
      eval (fun i => ((node i).val : ℂ)) (MvPolynomial.map σ (entry77GridTranslate idx size P)) =
        eval z (MvPolynomial.map σ P) := by
  intro z
  refine ⟨?_,entry77GridTranslate_eval idx size σ _⟩
  intro i j
  simp only [z, entry77GridOffset_idx hi, entry77ShiftGrid, Matrix.of_apply]

#print axioms entry77ShiftGrid_bounds
#print axioms entry77ShiftGrid_six
#print axioms entry77GridTranslate_target
#print axioms entry77GridTranslate_node
end
end Q484.Katz
