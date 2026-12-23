import Q484.Corners.Lift
namespace Q484.Tensor
open Q484.Compression Q484.Corners
noncomputable section
open scoped Classical

variable {R Shift Label I X Λ : Type}
abbrev N5Product (X Λ R I : Type) := X × Λ × (R → I)

def n5Split (r : R) (i : N5Product X Λ R I) :
    (X × Λ × ({k : R // k ≠ r} → I)) × I :=
  ((i.1,i.2.1,fun k => i.2.2 k.val),i.2.2 r)

def n5Lift (X Λ : Type) (r : R) (M : Matrix I I ℂ) :
    Matrix (N5Product X Λ R I) (N5Product X Λ R I) ℂ :=
  (registerShift (X × Λ × ({k : R // k ≠ r} → I)) M).submatrix (n5Split r) (n5Split r)

theorem n5LiftBlockZero (X Λ : Type) (box : R → I → Label)
    (M : R → Shift → Matrix I I ℂ)
    (zero : ∀ r a i j, box r i ≠ box r j → M r a i j = 0) :
    let cell := fun r (i : N5Product X Λ R I) => box r (i.2.2 r)
    let lift := fun r a => n5Lift X Λ r (M r a)
    (∀ r a i j, cell r i ≠ cell r j → lift r a i j = 0) ∧
    (∀ r a k, k ≠ r → ∀ i j, cell k i ≠ cell k j → lift r a i j = 0) := by
  intro cell lift
  constructor
  · intro r a i j hij
    change (if (n5Split r i).1 = (n5Split r j).1 then
      M r a (i.2.2 r) (j.2.2 r) else 0) = 0
    split
    · exact zero r a _ _ hij
    · rfl
  · intro r a k hk i j hij
    change (if (n5Split r i).1 = (n5Split r j).1 then
      M r a (i.2.2 r) (j.2.2 r) else 0) = 0
    apply if_neg
    intro he
    exact hij (congrArg (fun v : X × Λ × ({z : R // z ≠ r} → I) =>
      box k (v.2.2 ⟨k,hk⟩)) he)

theorem n5InsideBlockZero (X Λ W : Type) [DecidableEq W] [DecidableEq I]
    (σ : R → Shift → Equiv.Perm I) (c : R → Shift → ℂ) :
    let cell := fun r (i : N5Product X Λ R (W × I)) => (i.2.2 r).1
    let lift := fun r a => n5Lift X Λ r (insideMatrix W (σ r a) (c r a))
    (∀ r a i j, cell r i ≠ cell r j → lift r a i j = 0) ∧
    (∀ r a k, k ≠ r → ∀ i j, cell k i ≠ cell k j → lift r a i j = 0) := by
  apply n5LiftBlockZero X Λ (fun _ (i : W × I) => i.1)
    (fun r a => insideMatrix W (σ r a) (c r a))
  intro r a i j hij
  simp only [insideMatrix,Matrix.of_apply]
  apply ite_eq_right
  intro h
  have eq := congrArg (fun v : W × I => v.1) h
  exact hij eq
end
end Q484.Tensor
