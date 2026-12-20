import Q484.SingleCrystal.ChainPureSource
import Q484.Compression.KronRank
import Q484.Arch.ShiftedJet

namespace Q484.JointCrystal
open Q484.Crystal Q484.Readout Q484.Arch Q484.Compression Matrix
open scoped Classical Kronecker Fin.CommRing
noncomputable section

variable {I J : Type}  {N d : ℕ} [NeZero N]
    (h : Fin d ≃ Col I J)

def curvePureLift (x : FullGrid (Fin 2) N) (i : Fin d) : ZMod N :=
  match h i with
  | .scalar => x.1.val
  | .fixed l j => if j = 0 then -x.2.1 l else 0
  | .moving l j => x.2.2 j l
  | _ => 0

def curvePureFiber (N : ℕ) [NeZero N] :=
  {v : Fin d → ZMod N // v (h.symm .scalar) = 0 ∧
    curveBoxPair h (.inr (.inr 0)) v = 0 ∧ ∀ j, curveBoxPair h (.inr (.inl j)) v = 0}

instance : Fintype (curvePureFiber h N) := by unfold curvePureFiber; infer_instance

def curvePureSplit : (Fin d → ZMod N) ≃ curvePureFiber h N × FullGrid (Fin 2) N where
  toFun v := (⟨v - curvePureLift h (curvePureSource h () v),by
    refine ⟨?_,?_,?_⟩
    · simp [curvePureLift,curvePureSource]
    · funext l
      simp [curvePureLift,curvePureSource,curveBoxPair,curveBoxColumn]
    · intro j
      funext l
      simp [curvePureLift,curvePureSource,curveBoxPair,curveBoxColumn]⟩,curvePureSource h () v)
  invFun y := y.1.val + curvePureLift h y.2
  left_inv v := sub_add_cancel _ _
  right_inv := by
    rintro ⟨⟨v,hs,hl,hm⟩,x⟩
    have eq : curvePureSource h () (v + curvePureLift h x) = x := by
      apply Prod.ext
      · apply Fin.ext
        simp [curvePureSource,curvePureLift,hs,ZMod.val_natCast_of_lt x.1.isLt]
      apply Prod.ext
      · funext l
        have hx : v (h.symm (.fixed l 0)) = 0 := congrFun hl l
        simp [curvePureSource,curvePureLift,curveBoxPair,curveBoxColumn,hx]
      · funext j l
        have hx : v (h.symm (.moving l j)) = 0 := congrFun (hm j) l
        simp [curvePureSource,curvePureLift,curveBoxPair,curveBoxColumn,hx]
    apply Prod.ext
    · apply Subtype.ext
      change v + curvePureLift h x - curvePureLift h (curvePureSource h () (v + curvePureLift h x)) = v
      rw [eq,add_sub_cancel_right]
    · exact eq

#print axioms curvePureSplit
end
end Q484.JointCrystal


