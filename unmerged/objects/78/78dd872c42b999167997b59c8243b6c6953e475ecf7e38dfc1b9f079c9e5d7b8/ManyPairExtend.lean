import Q484.JointCrystal.ManyPairForms
import Q484.HeightComplex.FactorModeGrid

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height.ComplexFactor Matrix
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (h : Fin d ≃ Letter ι) (A : Frame ℂ) (U : ι → Frame ℂ)

def manyPairIndex : AnalyticIndex (fun _ : Option ι × Fin 2 => Empty) ≃ Fin (d+1) where
  toFun
    | none => 0
    | some (.inl (i,r)) => (h.symm (i.1,r,i.2)).succ
    | some (.inr j) => Empty.elim j.2
  invFun := Fin.cases none (fun j => some (.inl (((h j).1,(h j).2.2),(h j).2.1)))
  left_inv := by
    rintro (_ | (⟨⟨i,j⟩,r⟩ | ⟨i,z⟩))
    · rfl
    · simp
    · exact Empty.elim z
  right_inv := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp

@[simp] theorem manyPairIndex_none : manyPairIndex h none = 0 := rfl

@[simp] theorem manyPairIndex_log (i : Option ι × Fin 2) (r : Fin 2) :
    logIndex (manyPairIndex h) i r = (h.symm (i.1,r,i.2)).succ := rfl

def manyPairPeriod : Matrix (Fin (d+1)) (Fin (d+1)) ℂ :=
  Matrix.of (Fin.cons (Fin.cons 1 (fun _ => 0))
    (fun i => Fin.cons 0 (fun j =>
      leftFamily (fun a : Option ι => (2 * Real.pi * Complex.I : ℂ) • (a.elim A U)⁻¹) (h i) (h j))))

@[simp] theorem manyPairPeriod_zero_zero : manyPairPeriod h A U 0 0 = 1 := rfl
@[simp] theorem manyPairPeriod_zero_succ (j : Fin d) : manyPairPeriod h A U 0 j.succ = 0 := by
  simp [manyPairPeriod]
@[simp] theorem manyPairPeriod_succ_zero (i : Fin d) : manyPairPeriod h A U i.succ 0 = 0 := by
  simp [manyPairPeriod]
@[simp] theorem manyPairPeriod_succ_succ (i j : Fin d) :
    manyPairPeriod h A U i.succ j.succ =
      leftFamily (fun a : Option ι => (2 * Real.pi * Complex.I : ℂ) • (a.elim A U)⁻¹) (h i) (h j) := by
  simp [manyPairPeriod]
#print axioms manyPairPeriod_succ_succ
end
end Q484.JointCrystal

