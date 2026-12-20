import Q484.Katz.Entry77ColumnFull
import Q484.MixedFull.SignedSample
namespace Q484.Katz
open Q484.CrystalFull Q484.JointCrystal Q484.Height.ComplexFactor
noncomputable section
variable {d N : ℕ} (h : Fin d ≃ Letter Unit)
local notation "Ax" => Option Unit × Fin 2
local notation "Pt" => Fin (d+1) → ZMod N
local notation "Pair" => Fin 2 → ZMod N

def entry77GridColumn (x : Pt) (i : Ax) : Pair :=
  fun r => x (logIndex (manyPairIndex h) i r)

def entry77GridSplit : (Pt) ≃ ZMod N × ((Ax) → (Pair)) where
  toFun x := (x 0,entry77GridColumn h x)
  invFun y := Fin.cons y.1 (fun i => y.2 ((h i).1,(h i).2.2) (h i).2.1)
  left_inv := by
    intro x
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp [entry77GridColumn]
  right_inv := by
    intro y
    apply Prod.ext
    · rfl
    · funext i r
      simp [entry77GridColumn]

def entry77GridMove (π : Fin 2 → Equiv.Perm (Pair)) (i : Ax) : Equiv.Perm (Pair) :=
  i.1.elim (Equiv.refl _) (fun _ => π i.2)

def entry77GridPerm (π : Fin 2 → Equiv.Perm (Pair)) : Equiv.Perm (Pt) :=
  (entry77GridSplit h).trans ((Equiv.prodCongr (Equiv.refl _)
    (Equiv.piCongrRight (entry77GridMove π))).trans (entry77GridSplit h).symm)

theorem entry77GridPerm_spec (π : Fin 2 → Equiv.Perm (Pair)) (x : Pt) :
    entry77GridPerm h π x 0 = x 0 ∧
    ∀ i : Ax, entry77GridColumn h (entry77GridPerm h π x) i =
      entry77GridMove π i (entry77GridColumn h x i) := by
  have eq := (entry77GridSplit h).apply_symm_apply
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight (entry77GridMove π))) (entry77GridSplit h x))
  exact ⟨congrArg Prod.fst eq,fun i => congrFun (congrArg Prod.snd eq) i⟩

variable {T : Type} (left right : Fin 2 → ((Fin 2 → ZMod N) ≃ T))
def entry77GridShift : Equiv.Perm (Multiplicative (Pt)) :=
  let π := entry77GridPerm h (fun j => (left j).trans (right j).symm)
  ⟨fun x => Multiplicative.ofAdd (π x.toAdd), fun x => Multiplicative.ofAdd (π.symm x.toAdd),
   fun x => congrArg Multiplicative.ofAdd (π.symm_apply_apply x.toAdd),
   fun x => congrArg Multiplicative.ofAdd (π.apply_symm_apply x.toAdd)⟩

theorem entry77GridShift_spec (x : Multiplicative (Pt)) :
    let y := (entry77GridShift h left right x).toAdd
    y 0 = x.toAdd 0 ∧
      (∀ j, entry77GridColumn h y (none,j) = entry77GridColumn h x.toAdd (none,j)) ∧
      ∀ j, right j (entry77GridColumn h y (some (),j)) =
        left j (entry77GridColumn h x.toAdd (some (),j)) := by
  have eq := entry77GridPerm_spec h (fun j => (left j).trans (right j).symm) x.toAdd
  refine ⟨eq.1,fun j => eq.2 (none,j),fun j => ?_⟩
  exact (congrArg (right j) (eq.2 (some (),j))).trans ((right j).apply_symm_apply _)
#print axioms entry77GridShift_spec
end
end Q484.Katz

