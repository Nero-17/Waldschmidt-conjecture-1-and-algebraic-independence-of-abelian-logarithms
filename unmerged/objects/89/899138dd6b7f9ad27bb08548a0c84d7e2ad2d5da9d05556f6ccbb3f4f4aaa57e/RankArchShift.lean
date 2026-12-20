import Q484.HeightFull.ChosenGeneratorPoint
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height
noncomputable section
variable {I : Type} [LinearOrder I] {d N : ℕ}
    (e : Fin d ≃ Col I (PairIndex I))
    (r : I → ZMod N × ZMod N) (c : PairIndex I → ZMod N)
    (f : ZMod N → (I → ZMod N × ZMod N) → PureCopies (ZMod N) → PairIndex I → ZMod N)
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "D₀" => MOneCoords I (ZMod N) × PureCopies (ZMod N)

def rankArchLabels : G ≃ D₀ :=
  Equiv.trans (show G ≃ (Col I (PairIndex I) → ZMod N) from
    { toFun := fun y => y.toAdd ∘ e.symm
      invFun := fun x => Multiplicative.ofAdd (x ∘ e)
      left_inv := by intro y; simp [Function.comp_def]
      right_inv := by intro x; simp [Function.comp_def] })
    (columnSplit I N).toEquiv

def rankArchShiftLabels : Equiv.Perm D₀ where
  toFun
    | ((s,a,b),D) => ((s,a+s • r,b+f s a D+s • c),D)
  invFun
    | ((s,a,b),D) => ((s,a-s • r,b-s • c-f s (a-s • r) D),D)
  left_inv := by rintro ⟨⟨s,a,b⟩,D⟩; simp
  right_inv := by rintro ⟨⟨s,a,b⟩,D⟩; simp

def rankArchShift : Equiv.Perm G :=
  (rankArchLabels (N:=N) e).trans ((rankArchShiftLabels r c f).trans (rankArchLabels e).symm)

theorem rankArchShift_split (y : G) :
    let t := columnSplit I N (y.toAdd ∘ e.symm)
    columnSplit I N ((rankArchShift e r c f y).toAdd ∘ e.symm) =
      ((t.1.1,t.1.2.1+t.1.1 • r,t.1.2.2+f t.1.1 t.1.2.1 t.2+t.1.1 • c),t.2) := by
  exact (rankArchLabels (N:=N) e).apply_symm_apply
    (rankArchShiftLabels r c f (rankArchLabels e y))

#print axioms rankArchShift_split
end
end Q484.HeightGrid
