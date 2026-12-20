import Q484.JointCrystal.Entry75JinDirection
import Q484.Katz.Entry77ColumnNodePoly
namespace Q484.NodeVary
open Q484.Crystal Q484.JointCrystal Q484.Criterion Q484.CompareFull Q484.Readout Q484.HeightGrid
open MvPolynomial Matrix Q484.Smooth
open scoped Classical
set_option maxHeartbeats 2500000

theorem entry75FiberDirection {K I J ι κ : Type} [Field K] [NumberField K]
    {d k : ℕ} (ix : Fin d ≃ Col ι κ) (lift : Option (Col ι κ) → MarkParam I J)
    (φ : K →+* ℂ) (y : MarkParam I J → K) (M : Matrix (Fin d) (Fin d) ℂ) :
    let z := fun i => φ (y (lift (some (ix i))))
    globalFullTransform (fun _ : Fin k => M) (fun i =>
      φ (MvPolynomial.eval y ((jinDirectionData ix lift k K).coeff i))) =
      pureCoordinates k (Mᵀ *ᵥ (fun i => φ (jetDirection ι κ K (ix i)))) -
        φ (y (lift none)) • pureCoordinates k (Mᵀ *ᵥ z) := by
  intro z
  funext g
  have he := globalFullTransform_pure (fun _ : Fin k => M)
    (fun _ i => φ (jetDirection ι κ K (ix i))) g
  have ht := globalFullTransform_pure (fun _ : Fin k => M) (fun _ => z) g
  unfold globalFullTransform at he ht ⊢
  simp only [jinDirectionData,eval_sub,eval_mul,eval_prod,eval_C,eval_X,
    map_sub,map_mul,map_prod,pureCoordinates,Function.comp_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
  rw [← he, ← ht, Finset.mul_sum]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _)

#print axioms entry75FiberDirection
end Q484.NodeVary
