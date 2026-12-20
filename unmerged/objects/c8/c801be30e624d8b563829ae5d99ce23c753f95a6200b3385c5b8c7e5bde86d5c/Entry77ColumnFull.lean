import Q484.Katz.Entry77ColumnPair
import Q484.JointCrystal.ManyPairModeColumns
namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal Q484.CrystalFull Matrix Q484.Height.ComplexFactor Q484.FourierCut
noncomputable section
set_option maxHeartbeats 2200000
variable {d : ℕ} (h : Fin d ≃ Letter Unit)

def entry77ColumnFull : Fin (d+1) ≃ Col Empty Empty where
  toFun := entry77PairIdx h
  invFun c := Sum.elim (fun _ => 0) (fun i => (h.symm i).succ) (entry77ColumnPair c)
  left_inv := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp [entry77PairIdx]
  right_inv := by
    intro c
    apply entry77ColumnPair.injective
    dsimp only
    rcases entry77ColumnPair c with ⟨⟩ | i
    · rfl
    · simp [entry77PairIdx]

variable (U : Frame ℂ) (V : Unit → Frame ℂ)
theorem entry77FullForms (x : Fin (d+1) → ℂ) :
    let f := periodForms (manyPairIndex h) (manyPairPeriod h U V) (fun _ => false)
    let z := manyPairForms h U V
    f.x x = x 0 ∧ (∀ i, f.z i x = z.z i (x ∘ Fin.succ)) ∧
      (∀ i, f.t i x = z.t i (x ∘ Fin.succ)) ∧
      (∀ i j, f.γ i j x = z.γ i j (x ∘ Fin.succ)) := by
  intro f z
  have row (i : Option Unit × Fin 2) (r : Fin 2) :
      (manyPairPeriod h U V *ᵥ x) (logIndex (manyPairIndex h) i r) =
        manyPairRow h U V i r (x ∘ Fin.succ) := by
    rw [← manyPairPeriodRow]
    simp [mulVec,dotProduct,Fin.sum_univ_succ]
  refine ⟨?_,fun i => row i 0,fun i => row i 1,fun _ j => Empty.elim j⟩
  change (manyPairPeriod h U V *ᵥ x) 0 = x 0
  simp [mulVec,dotProduct,Fin.sum_univ_succ]

theorem entry77FullRaw (B : Frame ℂ) (m : MarkIndex Empty Empty → ℂ)
    (hu : U.det = modeTau) (hb : B.det ≠ 0) :
    manyPairPeriod h U (fun _ => U * B) *ᵥ (rawFrame U B m ∘ entry77ColumnFull h) =
      modeTau • (jetDirection Empty Empty ℂ ∘ entry77ColumnFull h) := by
  let A : Unit → Frame ℂ := fun _ => U * B
  have hr := entry77PairRaw h U B m
  have hd := entry77PairDirection h ℂ
  change manyPairPeriod h U A *ᵥ (rawFrame U B m ∘ entry77PairIdx h) =
      modeTau • (jetDirection Empty Empty ℂ ∘ entry77PairIdx h)
  rw [hr,hd]
  funext l
  cases l using Fin.cases with
  | zero => simp [mulVec,dotProduct,Fin.sum_univ_succ,hu]
  | succ j =>
    have row := manyPairPeriodRow h U A (pairEntry U A ∘ h) ((h j).1,(h j).2.2) (h j).2.1
    rw [manyPairIndex_log] at row
    simp only [Prod.mk.eta,Equiv.symm_apply_apply] at row
    have he : IsUnit ((h j).1.elim U A).det := by
      rw [isUnit_iff_ne_zero]
      cases (h j).1 with
      | none => exact hu.symm ▸ tau_ne
      | some a => exact by simpa [A,det_mul,hu] using mul_ne_zero tau_ne hb
    rw [show (pairEntry U (fun _ : Unit => U * B) ∘ h) = pairEntry U A ∘ h from rfl]
    have eq := congrArg (fun M : Frame ℂ => M (h j).2.1 (h j).2.2)
      (Matrix.nonsing_inv_mul ((h j).1.elim U A) he)
    simp only [Matrix.mul_apply] at eq
    simp only [mulVec,dotProduct,Fin.sum_univ_succ,manyPairPeriod_succ_zero,zero_mul,zero_add,
      Fin.cons_succ] at row ⊢
    rw [row]
    simp only [manyPairRow,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
      smul_eq_mul,Function.comp_apply,pairEntry,Equiv.apply_symm_apply,Pi.smul_apply,
      Fin.cons_succ,manyDirection,← eq,Finset.mul_sum,modeTau,mul_assoc]
#print axioms entry77FullForms
#print axioms entry77FullRaw
end
end Q484.Katz
