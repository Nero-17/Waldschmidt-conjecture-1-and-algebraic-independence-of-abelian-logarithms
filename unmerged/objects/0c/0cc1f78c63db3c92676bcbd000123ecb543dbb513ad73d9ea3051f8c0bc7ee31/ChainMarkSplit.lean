import Q484.SingleCrystal.ChainSource
import Q484.Compression.KronRank
import Q484.Arch.ShiftedJet

namespace Q484.JointCrystal
open Q484.Crystal Q484.Readout Q484.Arch Q484.Compression Matrix
open scoped Classical Kronecker Fin.CommRing
noncomputable section

variable {I J : Type} [DecidableEq I] {N d : ℕ} [NeZero N]
    (h : Fin d ≃ Col I J) (a : I)

def curveMarkLift (x : FullGrid (Fin 2) N) (i : Fin d) : ZMod N :=
  match h i with
  | .scalar => x.1.val
  | .log j l => if j = a then -x.2.1 l else 0
  | .moving l j => x.2.2 j l
  | _ => 0

def curveMarkFiber (N : ℕ) [NeZero N] :=
  {v : Fin d → ZMod N // v (h.symm .scalar) = 0 ∧
    curveBoxPair h (.inl a) v = 0 ∧ ∀ j, curveBoxPair h (.inr (.inl j)) v = 0}

instance : Fintype (curveMarkFiber h a N) := by unfold curveMarkFiber; infer_instance

def curveMarkSplit : (Fin d → ZMod N) ≃ curveMarkFiber h a N × FullGrid (Fin 2) N where
  toFun v := (⟨v - curveMarkLift h a (curveMarkedSource h a v),by
    refine ⟨?_,?_,?_⟩
    · simp [curveMarkLift,curveMarkedSource]
    · funext l
      simp [curveMarkLift,curveMarkedSource,curveBoxPair,curveBoxColumn]
    · intro j
      funext l
      simp [curveMarkLift,curveMarkedSource,curveBoxPair,curveBoxColumn]⟩,curveMarkedSource h a v)
  invFun y := y.1.val + curveMarkLift h a y.2
  left_inv v := sub_add_cancel _ _
  right_inv := by
    rintro ⟨⟨v,hs,hl,hm⟩,x⟩
    have eq : curveMarkedSource h a (v + curveMarkLift h a x) = x := by
      apply Prod.ext
      · apply Fin.ext
        simp [curveMarkedSource,curveMarkLift,hs,ZMod.val_natCast_of_lt x.1.isLt]
      apply Prod.ext
      · funext l
        have hx : v (h.symm (.log a l)) = 0 := congrFun hl l
        simp [curveMarkedSource,curveMarkLift,curveBoxPair,curveBoxColumn,hx]
      · funext j l
        have hx : v (h.symm (.moving l j)) = 0 := congrFun (hm j) l
        simp [curveMarkedSource,curveMarkLift,curveBoxPair,curveBoxColumn,hx]
    apply Prod.ext
    · apply Subtype.ext
      change v + curveMarkLift h a x - curveMarkLift h a (curveMarkedSource h a (v + curveMarkLift h a x)) = v
      rw [eq,add_sub_cancel_right]
    · exact eq

#print axioms curveMarkSplit
end
end Q484.JointCrystal
