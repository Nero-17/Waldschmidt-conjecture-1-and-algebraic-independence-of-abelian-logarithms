import Q484.JointCrystal.ManyArithmeticScalar
import Q484.Tensor.SliceMatrix
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Q484.Criterion Q484.Readout Q484.Tensor Matrix MvPolynomial
variable {S K V Z W I J : Type} [Fintype S] [DecidableEq S] [Field K] {N : ℕ}
  [Fintype I] [DecidableEq I]
noncomputable section

def manyScalarPolynomial (K S V : Type) [Field K] (h : ℕ) (a : Option (Letter S) → V) :
    MvPolynomial V K :=
  1 - X (a none) * X (a (some (none,0,0))) ^ (2*h)

theorem many_scalar_slice_eval (h : ℕ) (a : Option (Letter S) → V)
    (ops : Z → Matrix I I (MvPolynomial V K)) (words : W → List Z)
    (out : Matrix J I K) (input : Matrix I J K)
    (x : V → K) :
    (sliceMatrix ops words (manyScalarPolynomial K S V h a • out.map C) (input.map C)).map (eval x) =
      sliceMatrix (fun z => (ops z).map (eval x)) words
        ((1 - x (a none) * x (a (some (none,0,0))) ^ (2*h)) • out) input := by
  rw [sliceMatrix_map]
  congr 1 <;> ext i j <;> simp [manyScalarPolynomial]

theorem many_scalar_slice_true (h : ℕ) (a : Option (Letter S) → V)
    (ops : Z → Matrix I I (MvPolynomial V K)) (words : W → List Z)
    (out : Matrix J I K) (input : Matrix I J K)
    (x : V → K) (hx : x (a none) = 0) :
    (sliceMatrix ops words (manyScalarPolynomial K S V h a • out.map C) (input.map C)).map (eval x) =
      sliceMatrix (fun z => (ops z).map (eval x)) words out input := by
  rw [many_scalar_slice_eval,hx,zero_mul,sub_zero,one_smul]

theorem many_scalar_slice_grid (h : ℕ) (a : Option (Letter S) → V)
    (ops : Z → Matrix I I (MvPolynomial V K)) (words : W → List Z)
    (out : Matrix J I K) (input : Matrix I J K)
    (x : V → Fin N) :
    (sliceMatrix ops words (manyScalarPolynomial K S V h a • out.map C) (input.map C)).map
      (eval fun i => ((x i).val : K)) =
      sliceMatrix (fun z => (ops z).map (eval fun i => ((x i).val : K))) words
        (((manyWordWeight (x ∘ a) (fun _ : Fin (2*h) => (none,0,0))) : K) • out) input := by
  rw [many_scalar_slice_eval,many_scalar_grid]
  simp

theorem many_scalar_cost (h : ℕ) (x : Option (Letter S) → Fin N)
    (out : Matrix J I ℂ) {B : ℝ} (hb : ∀ i j, ‖out i j‖ ≤ B) (i : J) (j : I) :
    ‖((manyWordWeight x (fun _ : Fin (2*h) => (none,0,0)) : ℂ) • out) i j‖ ≤
       (1 + (N : ℝ)*N^(2*h))*B := by
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul]
  exact mul_le_mul (manyWordWeight_bound x _) (hb i j) (norm_nonneg _) (by positivity)
end
end Q484.JointCrystal

