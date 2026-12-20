import Q484.JointCrystal.ManyPairCompat
import Q484.JointCrystal.ManyArithmeticBlock
import Q484.JointCrystal.JetSample
import Q484.Crystal.Frame
namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal Q484.CrystalFull Matrix
noncomputable section

def entry77ColumnPair : Col Empty Empty ≃ Unit ⊕ Letter Unit where
  toFun
    | .scalar => .inl ()
    | .log i _ => Empty.elim i
    | .center j => Empty.elim j
    | .fixed a b => .inr (none,a,b)
    | .moving a b => .inr (some (),a,b)
  invFun
    | .inl _ => .scalar
    | .inr (none,a,b) => .fixed a b
    | .inr (some _,a,b) => .moving a b
  left_inv := by rintro (_ | i | j | _ | _) <;> first | rfl | contradiction
  right_inv := by rintro (⟨⟩ | ⟨_ | ⟨⟩,a,b⟩) <;> rfl

variable {d : ℕ} (h : Fin d ≃ Letter Unit)

def entry77PairIdx : Fin (d+1) → Col Empty Empty :=
  Fin.cons .scalar (fun i => entry77ColumnPair.symm (.inr (h i)))

theorem entry77PairRaw (U B : Frame ℂ) (m : MarkIndex Empty Empty → ℂ) :
    rawFrame U B m ∘ entry77PairIdx h =
      Fin.cons U.det (pairEntry U (fun _ : Unit => U * B) ∘ h) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    simp only [entry77PairIdx,Function.comp_apply,Fin.cons_succ]
    rcases h j with ⟨_ | ⟨⟩,a,b⟩ <;> rfl

theorem entry77PairDirection (K : Type) [Field K] :
    jetDirection Empty Empty K ∘ entry77PairIdx h =
      Fin.cons 1 (manyDirection Unit K ∘ h) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    simp only [entry77PairIdx,Function.comp_apply,Fin.cons_succ]
    rcases h j with ⟨_ | ⟨⟩,a,b⟩ <;> rfl

theorem entry77PairPeriod (U : Frame ℂ) (V : Unit → Frame ℂ) (x : Fin d → ℂ) :
    manyPairPeriod h U V *ᵥ (Fin.cons 1 x : Fin (d+1) → ℂ) =
    manyPairPeriod h U V *ᵥ (Fin.cons 0 x : Fin (d+1) → ℂ) + Pi.single 0 1 := by
  funext i
  cases i using Fin.cases <;> simp [mulVec,dotProduct,Fin.sum_univ_succ,Pi.single_apply]
#print axioms entry77PairRaw
#print axioms entry77PairDirection
#print axioms entry77PairPeriod
end
end Q484.Katz
