import Q484.Katz.Entry77GridKeep
namespace Q484.Katz
open Q484.CrystalFull Q484.JointCrystal Q484.Height.ComplexFactor Q484.Height.MarkedProjection
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {d N : ℕ} [NeZero N] (h : Fin d ≃ Letter Unit) {F : Type} [Field F]
local notation "Pt" => Multiplicative (Fin (d+1) → ZMod N)

def entry77GridRepeatAt (x : Pt) (i : Entry77Axes) : Pt :=
  Multiplicative.ofAdd ((entry77GridSplit h).symm
    (x.toAdd 0,fun _ => entry77GridColumn h x.toAdd i))

theorem entry77GridRepeat_spec (x : Pt) (i j : Entry77Axes) :
    entry77GridColumn h (entry77GridRepeatAt h x i).toAdd j = entry77GridColumn h x.toAdd i :=
  congrFun (congrArg Prod.snd ((entry77GridSplit h).apply_symm_apply
    (x.toAdd 0,fun _ => entry77GridColumn h x.toAdd i))) j

def entry77GridRepeat (v : Pt → Values (F:=F) Entry77Labels) (x : Pt) :
    Values (F:=F) Entry77Labels where
  X := (v x).X
  B i := (v (entry77GridRepeatAt h x i)).B (none,i.2)
  W i := (v (entry77GridRepeatAt h x i)).W (none,i.2)
  W' i := (v (entry77GridRepeatAt h x i)).W' (none,i.2)
  U _ j := Empty.elim j
  Y _ j := Empty.elim j

theorem entry77GridRepeat_values (U : Frame ℂ) (V : Unit → Frame ℂ)
    (τ : F →+* ℂ) (E : Entry77Axes → EllipticChart Entry77Labels)
    (v : Pt → Values (F:=F) Entry77Labels)
    (grid : ∀ x : Pt, x.toAdd ∉ entry77GridSmall h N →
      GridManyValues τ (v x) (periodForms (manyPairIndex h) (manyPairPeriod h U V)
        (fun _ => false)) E (entry77GridArg x))
    (x : Pt) (hx : x.toAdd ∉ entry77GridSmall h N) :
    GridManyValues τ (entry77GridRepeat h v x)
      (periodForms (manyPairIndex h) (manyPairPeriod h U (fun _ => U)) (fun _ => false))
      (fun i => E (none,i.2)) (entry77GridArg x) := by
  have keep (i : Entry77Axes) : (entry77GridRepeatAt h x i).toAdd ∉ entry77GridSmall h N := by
    intro bad
    obtain ⟨_,j,hj⟩ := Finset.mem_filter.mp bad
    obtain ⟨r,hr⟩ := entry77GridSmall_keep h N hx i
    exact hr ((congrFun (entry77GridRepeat_spec h x i j) r).symm.trans (hj r))
  let A := periodForms (manyPairIndex h) (manyPairPeriod h U V) (fun _ => false)
  let B := periodForms (manyPairIndex h) (manyPairPeriod h U (fun _ => U)) (fun _ => false)
  have axes (i : Entry77Axes) :
      A.z (none,i.2) (entry77GridArg (entry77GridRepeatAt h x i)) = B.z i (entry77GridArg x) ∧
      A.t (none,i.2) (entry77GridArg (entry77GridRepeatAt h x i)) = B.t i (entry77GridArg x) := by
    have l := entry77GridShiftColumn h U V (entry77GridRepeatAt h x i) (none,i.2)
    have r := entry77GridShiftColumn h U (fun _ => U) x i
    have eq : i.1.elim U (fun _ => U) = U := by cases i.1 <;> rfl
    dsimp only at l r
    rw [entry77GridRepeat_spec] at l
    rw [eq] at r
    exact ⟨l.1.trans r.1.symm,l.2.trans r.2.symm⟩
  refine ⟨?_,?_,?_,?_,fun _ j => Empty.elim j,fun _ j => Empty.elim j,?_,
    fun _ j => Empty.elim j,fun _ j => Empty.elim j⟩
  · exact (grid x hx).scalar.trans ((entry77FullForms h U V _).1.trans
      (entry77FullForms h U (fun _ => U) (entry77GridArg x)).1.symm)
  · intro i
    refine ((grid _ (keep i)).second (none,i.2)).trans ?_
    exact congrArg₂ (fun a z => a - (E (none,i.2)).ζ z) (axes i).2 (axes i).1
  · intro i
    exact ((grid _ (keep i)).wp (none,i.2)).trans (congrArg (E (none,i.2)).X (axes i).1)
  · intro i
    exact ((grid _ (keep i)).wp' (none,i.2)).trans (congrArg (E (none,i.2)).Y (axes i).1)
  · intro i
    change (E (none,i.2)).S (B.z i (entry77GridArg x)) ≠ 0
    rw [← (axes i).1]
    exact (grid _ (keep i)).regular _
#print axioms entry77GridRepeat_values
end
end Q484.Katz
