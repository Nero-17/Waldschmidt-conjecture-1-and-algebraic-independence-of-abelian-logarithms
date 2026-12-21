import Q484.CrystalFull.ManyAction

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull
noncomputable section
variable {σ : Type} {D : ℕ}

abbrev ManyNode (σ : Type) (D : ℕ) := σ → Fin 5 → Fin (D+1)

def manyNodeNat (y : ManyNode σ D) (s : σ) (t : Fin 5) : ℕ := (y s t).val

theorem manyNodeNat_injective : Function.Injective (manyNodeNat (σ := σ) (D := D)) := by
  intro y z h
  funext s t
  exact Fin.ext (congrFun (congrFun h s) t)

theorem manyNode_exists (a : σ → Fin 5 → ℕ) (ha : ∀ s t, a s t ≤ D) :
    ∃ y : ManyNode σ D, manyNodeNat y = a :=
  ⟨fun s t => ⟨a s t, Nat.lt_succ_of_le (ha s t)⟩, rfl⟩

def manyNodeMatrix (R : Type) [Field R] (y : ManyNode σ D) (s : σ) : Frame R :=
  fiveShears (fun t => (manyNodeNat y s t : R))

theorem manyNodeMatrix_det (R : Type) [Field R] (y : ManyNode σ D) (s : σ) :
    (manyNodeMatrix R y s).det = 1 := fiveShears_det _

def manyNodeBlock (y : ManyNode σ D) (i : Option σ) : Frame ℤ :=
  i.elim 1 (fun s => intWord (fun t => (manyNodeNat y s t : ℤ)))

theorem manyNodeBlock_cast {R : Type} [Field R] (y : ManyNode σ D) (i : Option σ)
    (j k : Fin 2) : (manyNodeBlock y i j k : R) =
      (i.elim (1 : Frame R) (manyNodeMatrix R y)) j k := by
  cases i with
  | none => simp [manyNodeBlock, Matrix.one_apply]
  | some s => simp [manyNodeBlock, intWord_cast, manyNodeMatrix]

end
end Q484.JointCrystal
