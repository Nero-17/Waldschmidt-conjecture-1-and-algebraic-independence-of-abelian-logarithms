import Q484.Unnumbered.ControllerFiniteOutputN7

namespace Q484.Unnumbered
open scoped Classical
noncomputable section

structure PinsActualN7 where
  V : Type
  Selector : Type
  Descriptor : Type
  settings : Fintype V
  selectors : Fintype Selector
  descriptors : Fintype Descriptor
  accepted : Selector → Descriptor → Prop
  old : Selector → ℤ
  shift : Descriptor → ℤ
  requested : V → ℤ
  weight : V → ℤ

attribute [instance] PinsActualN7.settings PinsActualN7.selectors PinsActualN7.descriptors

namespace PinsActualN7
variable (D : PinsActualN7)

abbrev Legal (v : D.V) := {q : D.Selector × D.Descriptor //
  D.accepted q.1 q.2 ∧ D.old q.1 + D.shift q.2 = D.requested v}

variable {n d : ℕ} (rows : ∀ v, ControllerRows n (D.Legal v))
  (network : ∀ v : D.V, (Fin (rows v).slots → Bool) →
    (Fin (rows v).slots → Bool) → Matrix (Fin d) (Fin d) ℝ)

def plan : ControllerPlan n d where
  rails := Fin d
  label := id
  separate := Function.injective_id
  V := D.V
  settings := D.settings
  Pair := D.Legal
  valid := fun _ => inferInstance
  rows := rows
  exponent := D.weight
  network := fun v _ => network v

def pins (v : D.V) (s : D.Selector) (a : D.Descriptor) :
    Fin (rows v).slots → Bool :=
  if h : D.accepted s a ∧ D.old s + D.shift a = D.requested v then
    (rows v).tape ⟨(s,a),h⟩ else fun _ => false

def pairs : ValidPairsN6 (D.plan rows network) where
  Selector := D.Selector
  Descriptor := D.Descriptor
  finiteSelector := D.selectors
  finiteDescriptor := D.descriptors
  accepted := D.accepted
  old := D.old
  shift := D.shift
  requested := D.requested
  weight := D.weight
  weight_eq := fun _ => rfl
  pins := D.pins rows
  identify := fun v => Equiv.refl (D.Legal v)
  preserve := by
    intro v q
    unfold pins
    rw [dif_pos q.property]
    rfl
  main := fun v b => network v b b
  network_eq := fun _ _ _ => rfl

theorem total (u : Fin n → Bool) :
    (∑ s, (D.plan rows network).finiteOutputN7 u s) =
      1 + (D.pairs rows network).rawPairSumN7 :=
  (D.plan rows network).finiteControllerN7 (D.pairs rows network) u

end PinsActualN7
end
#print axioms PinsActualN7.total
end Q484.Unnumbered
