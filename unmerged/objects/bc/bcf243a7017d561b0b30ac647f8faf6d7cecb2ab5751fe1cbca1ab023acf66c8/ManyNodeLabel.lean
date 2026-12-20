import Q484.JointCrystal.ManyNodeActualPerm
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Readout Q484.Upper Matrix
open scoped Classical
noncomputable section
variable {N : ℕ} [NeZero N] {A : Type} [AddCommGroup A]
    (β : killedBy N A ≃+ ZMod N × ZMod N)

def manyNodeLabel : (Fin 2 → ZMod N) →+ A where
  toFun := curveBoxTorsion β
  map_zero' := congrArg Subtype.val (map_zero β.symm)
  map_add' v w := congrArg Subtype.val (map_add β.symm (v 0,v 1) (w 0,w 1))

theorem manyNodeLabelInj : Function.Injective (manyNodeLabel β) :=
  curveBoxTorsion_injective β

theorem manyNodeLabelOnto (t : A) (ht : N • t = 0) : ∃ v, manyNodeLabel β v = t := by
  let x : killedBy N A := ⟨t,ht⟩
  let y := β x
  refine ⟨fun j => if j = 0 then y.1 else y.2,?_⟩
  change (β.symm (y.1,y.2)).val = t
  exact congrArg Subtype.val (β.symm_apply_apply x)

#print axioms manyNodeLabelOnto
end
end Q484.JointCrystal
