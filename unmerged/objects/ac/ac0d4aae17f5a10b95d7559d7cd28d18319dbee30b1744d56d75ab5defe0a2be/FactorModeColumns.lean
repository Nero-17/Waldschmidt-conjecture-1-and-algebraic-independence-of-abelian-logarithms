import Q484.HeightComplex.FactorModeSplit
import Q484.HeightFull.MarkedDeletion
import Q484.Height.PureCopies

namespace Q484.Height.ComplexFactor
open Q484.Crystal Q484.CompareFull Q484.QuantTheta MarkedProjection
noncomputable section
variable {I : Type} [LinearOrder I] {d m : ℕ}

abbrev upperMarks (i : I) := {j : I // i ≤ j}

abbrev modeLabelsFintype [Fintype I] (i : I ⊕ (Bool × Fin 2)) :
    Fintype (Labels (upperMarks (I := I)) i) := by
  cases i with
  | inl k => exact inferInstanceAs (Fintype (upperMarks k))
  | inr _ => exact inferInstanceAs (Fintype Empty)

abbrev modeIndex (I : Type) [LinearOrder I] :=
  Option (((I ⊕ (Bool × Fin 2)) × Fin 2) ⊕ Sigma (Labels (upperMarks (I := I))))

def modeColumns (I : Type) [LinearOrder I] : modeIndex I ≃ Col I (PairIndex I) where
  toFun
    | none => .scalar
    | some (.inl (.inl i,t)) => .log i t
    | some (.inl (.inr (false,j),t)) => .fixed t j
    | some (.inl (.inr (true,j),t)) => .moving t j
    | some (.inr ⟨.inl i,j⟩) => .center ⟨(i,j.val),j.property⟩
    | some (.inr ⟨.inr _,j⟩) => Empty.elim j
  invFun
    | .scalar => none
    | .log i t => some (.inl (.inl i,t))
    | .fixed t j => some (.inl (.inr (false,j),t))
    | .moving t j => some (.inl (.inr (true,j),t))
    | .center p => some (.inr ⟨.inl p.val.1,⟨p.val.2,p.property⟩⟩)
  left_inv := by
    rintro (_ | (⟨i,t⟩ | ⟨i,j⟩))
    · rfl
    · rcases i with i | ⟨b,k⟩
      · rfl
      · cases b <;> rfl
    · cases i with
      | inl i => rfl
      | inr i => exact Empty.elim j
  right_inv := by intro c; cases c <;> rfl

def columnFlip : Col I (PairIndex I) → Bool
  | .log _ _ | .center _ => true
  | _ => false

def flipFrequency (s : Fin d → Bool) (w : BoundedFrequency d m) : BoundedFrequency d m :=
  ⟨fun j => if s j then -w.val j else w.val j, fun j => by
    by_cases h : s j = true <;> simpa [h] using w.property j⟩

def flipLabel (s : Fin d → Bool) (y : Fin d → ℂ) (j : Fin d) :=
  if s j then -y j else y j

theorem flip_phase (s : Fin d → Bool) (w : BoundedFrequency d m) (y : Fin d → ℂ) :
    sourceModeLinear (flipFrequency s w) (flipLabel s y) = sourceModeLinear w y := by
  rw [sourceModeLinear_apply, sourceModeLinear_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : s j = true <;> simp [flipFrequency, flipLabel, h]

theorem flip_center (f : Col I (PairIndex I) ≃ Fin d) (w : BoundedFrequency d m)
    (i : I) (j : upperMarks i) :
    modeH (flipFrequency (columnFlip ∘ f.symm) w) ((modeColumns I).trans f) (.inl i) j =
      w.val (f (.center ⟨(i,j.val),j.property⟩)) := by
  simp [modeH, flipFrequency, modeColumns, columnFlip]

open scoped Matrix in
theorem flip_split [Fintype I] (f : Col I (PairIndex I) ≃ Fin d)
    (M : Matrix (Fin d) (Fin d) ℂ) (w : BoundedFrequency d m)
    (hM : IsUnit M.det) (htor : modeTorColumns M ((modeColumns I).trans f))
    (y : Fin d → ℂ) :
    letI := modeLabelsFintype (I := I)
    let e := (modeColumns I).trans f
    let s := columnFlip ∘ f.symm
    let w' := flipFrequency s w
    let v := M *ᵥ flipLabel s y
    sourceModeLinear w y = modeCoeff M w' (e none) * v (e none) +
      ∑ i, (modeA M w' e i * v (e (some (.inl (i,0)))) +
        modeB M w' e i * v (e (some (.inl (i,1)))) +
        ∑ j, (modeH w' e i j : ℂ) * v (e (some (.inr ⟨i,j⟩)))) := by
  letI := modeLabelsFintype (I := I)
  intro e s w' v
  rw [← flip_phase s w y]
  exact mode_split M w' e hM htor (flipLabel s y) (v (e none))
    (fun i => v (e (some (.inl (i,0))))) (fun i => v (e (some (.inl (i,1)))))
    (fun i j => v (e (some (.inr ⟨i,j⟩)))) rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

end
end Q484.Height.ComplexFactor

