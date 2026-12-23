import Q484.Tensor.AssignedChain
import Q484.Spectral.PolynomialStep
import Q484.Spectral.WeightedChain
import Q484.Spectral.GaussianLaurent

namespace Q484.Tensor
open Q484.Spectral Polynomial
noncomputable section
set_option maxHeartbeats 1800000

variable {s d t A ρ : ℕ} {I H : Type} [DecidableEq I]

def u29Swap (I H : Type) (A : ℕ) : (I × (Fin A × H)) ≃ Fin A × (I × H) where
  toFun u := (u.2.1, u.1, u.2.2)
  invFun u := (u.2.1, u.1, u.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable (c : Fin s → Fin 2 → Fin A → Matrix H H GaussianInt[X])
  (P : Fin s → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X])
  (Q : Fin s → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X])

def u29V (j : Fin s) (b : Bool) : Matrix (Fin A × H) (Fin A × H) GaussianInt[X] :=
  Matrix.of fun u v => if u.1 = v.1 then c j.rev (if b then 1 else 0) u.1 u.2 v.2 else 0

def u29P (j : Fin s) (b : Bool) :=
  (P j.rev (if b then 1 else 0)).submatrix (u29Swap I H A) id

def u29Q (j : Fin s) (b : Bool) :=
  (Q j.rev (if b then 1 else 0)).submatrix id (u29Swap I H A)

def u29M (bits : Fin s → Fin 2) (k : ℕ) :
    Matrix (I × (Fin A × H)) (I × (Fin A × H)) GaussianInt[X] :=
  if hi : k < s then
    let j := (⟨k,hi⟩ : Fin s).rev
    let bit := decide (bits ⟨k,hi⟩ = 1)
    polynomialStep (u29V c j bit) (u29P P j bit) (u29Q Q j bit)
  else 0

private theorem u29Bit (a : Fin 2) :
    (if decide (a = 1) then (1 : Fin 2) else 0) = a := by
  fin_cases a <;> decide

theorem u29StationRelabel (bits : Fin s → Fin 2) (k : ℕ) (hk : k < s) :
    u29M c P Q bits k = (assignedStation c P Q bits k).submatrix
      (u29Swap I H A) (u29Swap I H A) := by
  apply Matrix.ext
  intro u v
  have hm (j : Fin s) (b : Fin 2) :
      ((P j b).submatrix (u29Swap I H A) id * (Q j b).submatrix id (u29Swap I H A)) u v =
      (P j b * Q j b) (u29Swap I H A u) (u29Swap I H A v) := by
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  simp only [u29M, dif_pos hk, polynomialStep, u29P, u29Q, u29V, Fin.rev_rev,
    u29Bit, assignedStation, stationAtBit, Matrix.submatrix_apply, Matrix.of_apply,
    assignedPolynomial, hm]
  by_cases h : u.1 = v.1 <;> by_cases h' : u.2.1 = v.2.1 <;>
    simp [u29Swap, h, h']

variable [Fintype I] [Fintype H] [DecidableEq H]

theorem u29ChainRelabel (bits : Fin s → Fin 2) (k : ℕ) (hk : k ≤ s) :
    polynomialChain (u29M c P Q bits) k =
      (polynomialChain (assignedStation c P Q bits) k).submatrix
        (u29Swap I H A) (u29Swap I H A) := by
  induction k with
  | zero =>
    rw [polynomialChain, polynomialChain, Matrix.submatrix_one_equiv]
  | succ k ih =>
    rw [polynomialChain, polynomialChain, u29StationRelabel c P Q bits k (by omega),
      ih (by omega), Matrix.submatrix_mul_equiv]

theorem u29AssignedPolynomialRelabel (q : GaussianInt[X])
    (L : Matrix (EndIndex s d) (Fin A × (I × H)) GaussianInt[X])
    (R : Matrix (Fin A × (I × H)) (EndIndex s d) GaussianInt[X])
    (y : ChainEntries s d t) :
    assignedChain c P Q q L R y =
      weightedChain q (u29M c P Q) (L.submatrix id (u29Swap I H A))
        (R.submatrix (u29Swap I H A) id) y := by
  unfold assignedChain weightedChain
  congr 1
  refine Finset.prod_congr rfl ?_
  intro k _
  rw [u29ChainRelabel c P Q _ s le_rfl, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

theorem u29AssignedSum {J : Type} [Fintype J] {I' H' : J → Type}
    [∀ j, Fintype (I' j)] [∀ j, Fintype (H' j)]
    [∀ j, DecidableEq (I' j)] [∀ j, DecidableEq (H' j)]
    {a r : J → ℕ}
    (blocks : ∀ j, Fin s → Fin 2 → Fin (a j) → Matrix (H' j) (H' j) GaussianInt[X])
    (p : ∀ j, Fin s → Fin 2 → Matrix (Fin (a j) × (I' j × H' j)) (Fin (r j)) GaussianInt[X])
    (z : ∀ j, Fin s → Fin 2 → Matrix (Fin (r j)) (Fin (a j) × (I' j × H' j)) GaussianInt[X])
    (q : J → GaussianInt[X])
    (left : ∀ j, Matrix (EndIndex s d) (Fin (a j) × (I' j × H' j)) GaussianInt[X])
    (right : ∀ j, Matrix (Fin (a j) × (I' j × H' j)) (EndIndex s d) GaussianInt[X])
    (y : ChainEntries s d t) (shift : ℕ) :
    let old := ∑ j, assignedChain (blocks j) (p j) (z j) (q j) (left j) (right j) y
    let new := ∑ j, weightedChain (q j) (u29M (blocks j) (p j) (z j))
      ((left j).submatrix id (u29Swap (I' j) (H' j) (a j)))
      ((right j).submatrix (u29Swap (I' j) (H' j) (a j)) id) y
    old = new ∧ gaussianSupport shift old = gaussianSupport shift new ∧
      gaussianRealCoeff shift old = gaussianRealCoeff shift new := by
  intro old new
  have eq : old = new := by
    unfold old new
    refine Finset.sum_congr rfl ?_
    intro j _
    exact u29AssignedPolynomialRelabel (blocks j) (p j) (z j) (q j) (left j) (right j) y
  exact ⟨eq, congrArg (gaussianSupport shift) eq, congrArg (gaussianRealCoeff shift) eq⟩

#print axioms u29AssignedPolynomialRelabel
#print axioms u29AssignedSum
end
end Q484.Tensor
