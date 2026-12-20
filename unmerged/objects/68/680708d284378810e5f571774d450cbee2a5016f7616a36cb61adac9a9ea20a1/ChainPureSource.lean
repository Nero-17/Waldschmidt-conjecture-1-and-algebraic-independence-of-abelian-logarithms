import Q484.SingleCrystal.ChainSource
namespace Q484.JointCrystal
open Q484.Crystal Q484.Readout
open scoped Classical
noncomputable section
variable {I J : Type} {d N : ℕ} [NeZero N] (h : Fin d ≃ Col I J)

def curvePureSource (_ : Unit) (x : Fin d → ZMod N) : FullGrid (Fin 2) N :=
  (⟨(x (h.symm .scalar)).val, ZMod.val_lt _⟩, -curveBoxPair h (.inr (.inr 0)) x,
    fun j => curveBoxPair h (.inr (.inl j)) x)

end
end Q484.JointCrystal
