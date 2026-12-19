import Q484.HeightGrid.HJet

namespace Q484.HeightDisk
open Q484.HeightGrid
variable {K : Type} [NormedField K]
set_option maxHeartbeats 1050000

private noncomputable def jetXY (x y g₂ : K) (m : ℕ) : K × K :=
  match m with
  | 0 => (x,y)
  | n+1 => ((jetXY x y g₂ n).2,
      6 * (∑ i ∈ Finset.range (n+1), if _h : i < n+1 then
        (n.choose i : K) * ((jetXY x y g₂ i).1 * (jetXY x y g₂ (n-i)).1) else 0) -
        (if n = 0 then g₂ / 2 else 0))
termination_by m
decreasing_by all_goals omega

theorem jetExists (x y b g₂ : K) :
    ∃ X Y B : ℕ → K, HJet X Y B g₂ ∧ X 0 = x ∧ Y 0 = y ∧ B 0 = b := by
  let X := fun n => (jetXY x y g₂ n).1
  let Y := fun n => (jetXY x y g₂ n).2
  let B := fun n => if n = 0 then b else X (n-1)
  refine ⟨X,Y,B,⟨?_,?_,?_⟩,by simp [X,jetXY],by simp [Y,jetXY],by simp [B]⟩
  · intro n
    unfold X Y
    rw [jetXY]
  · intro n
    unfold X Y
    rw [jetXY]
    dsimp only
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    rw [dif_pos (Finset.mem_range.mp hi)]
  · intro n
    simp [B]

#print axioms jetExists
end Q484.HeightDisk
