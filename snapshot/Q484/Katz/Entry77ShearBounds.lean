import Q484.Katz.Entry77MarkParam
import Q484.JointCrystal.GridBounds
namespace Q484.Katz
open Q484.HeightGrid Q484.Crystal Q484.JointCrystal
set_option maxHeartbeats 1000000

def entry77ShearIdx : Fin 5 ↪ MarkParam (Fin 2) Empty where
  toFun := ![entry77Idx (0,0), entry77Idx (0,1), entry77Idx (1,0), entry77Idx (1,1), .inr 0]
  inj' := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide

theorem entry77ShearLift {K : Type} [Field K] (B : Matrix (Fin 2) (Fin 2) K) (h : B.det = 1) :
    ∃ z : MarkParam (Fin 2) Empty → K, fiveShears (fun i => z (entry77ShearIdx i)) = B := by
  classical
  obtain ⟨u,hu⟩ := fiveShears_surj B h
  refine ⟨Function.extend entry77ShearIdx u (fun _ => 0),?_⟩
  have he : (fun i => Function.extend entry77ShearIdx u (fun _ => 0) (entry77ShearIdx i)) = u :=
    funext fun i => entry77ShearIdx.injective.extend_apply _ _ i
  rw [he,hu]

variable {size : ℕ}
theorem entry77ShearBounds (node : MarkParam (Fin 2) Empty → Fin size) :
    let B := fiveShears (fun i => ((node (entry77ShearIdx i)).val : ℂ))
    B.det = 1 ∧ (∀ i j, ‖B i j‖ ≤ (1+(size:ℝ))^5) ∧
      ∀ i j, ‖B⁻¹ i j‖ ≤ (1+(size:ℝ))^5 := by
  have h := gridShearBounds (node ∘ entry77ShearIdx)
  exact ⟨fiveShears_det _, fun i j => (h i j).1, fun i j => (h i j).2⟩

theorem entry77ShearPower (node : MarkParam (Fin 2) Empty → Fin size)
    {m A : ℕ} (hsize : size ≤ m^A) (hm : 2 ≤ m) :
    let B := fiveShears (fun i => ((node (entry77ShearIdx i)).val : ℂ))
    B.det = 1 ∧ (∀ i j, ‖B i j‖ ≤ (m:ℝ)^(5*(A+1))) ∧
      ∀ i j, ‖B⁻¹ i j‖ ≤ (m:ℝ)^(5*(A+1)) := by
  obtain ⟨hd,hb,hi⟩ := entry77ShearBounds node
  have hs : (1+(size:ℝ))^5 ≤ (m:ℝ)^(5*(A+1)) := by
    rw [Nat.mul_comm 5, pow_mul, pow_succ (m:ℝ) A]
    apply pow_le_pow_left₀ (by positivity)
    have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
    have h : (size:ℝ) ≤ (m:ℝ)^A := by exact_mod_cast hsize
    nlinarith [one_le_pow₀ (show 1 ≤ (m:ℝ) by linarith) (n:=A)]
  exact ⟨hd, fun i j => (hb i j).trans hs, fun i j => (hi i j).trans hs⟩
#print axioms entry77ShearLift
#print axioms entry77ShearBounds
#print axioms entry77ShearPower
end Q484.Katz
