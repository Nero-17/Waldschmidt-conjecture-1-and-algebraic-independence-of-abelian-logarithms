import Q484.JointCrystal.ManyActualEntryLocal
import Q484.Tensor.SliceMatrix

namespace Q484.Signed.Direct
open Q484.JointCrystal Q484.CrystalFull Q484.Tensor
noncomputable section
variable {S I J Z W E : Type} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    {h L : ℕ} (a : Option (Letter S) → Fin L)

def manyOut (out : Words S h → Matrix J I ℂ) : Matrix J I ℂ :=
  Matrix.of fun i j => ∑ w, (manyWordWeight a w : ℂ) * out w i j

theorem manyOut_bound (out : Words S h → Matrix J I ℂ) {B : ℝ} (hb : 0 ≤ B)
    (ho : ∀ w i j, ‖out w i j‖ ≤ B) (i : J) (j : I) :
    ‖manyOut a out i j‖ ≤ manyWordCost S h L * B := by
  unfold manyOut
  rw [Matrix.of_apply]
  refine (norm_sum_le _ _).trans ?_
  have hw : (∑ w : Words S h, ‖(manyWordWeight a w : ℂ)‖) ≤ manyWordCost S h L := by
    simpa only [manyWordCost,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun w _ => manyWordWeight_bound a (k:=h) w)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw hb)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun w _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ho w i j) (norm_nonneg _)

theorem manyWordSum_slice {F : Type} [Field F] [NumberField F]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (read : W × J → J → E →L[ℂ] ℂ) (Y : (F →ₐ[ℚ] ℂ) → Words S h → E) (φ : F →ₐ[ℚ] ℂ)
    (ops : Z → Matrix I I ℂ) (words : W → List Z)
    (out : Words S h → Matrix J I ℂ) (input : Matrix I J ℂ)
    (model : ∀ w i j, read i j (Y φ w) = sliceMatrix ops words (out w) input i j)
    (i : W × J) (j : J) :
    read i j (manyWordSum a Y φ) = sliceMatrix ops words (manyOut a out) input i j := by
  simp only [manyWordSum,map_sum,map_smul,smul_eq_mul,model,sliceMatrix,Matrix.of_apply,
    Matrix.mul_apply,manyOut,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

#print axioms manyWordSum_slice
#print axioms manyOut_bound
end
end Q484.Signed.Direct


