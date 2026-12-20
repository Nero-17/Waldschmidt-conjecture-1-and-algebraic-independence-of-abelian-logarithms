import Q484.HeightFull.SigmaExtension
import Q484.HeightFull.PointBiextension

namespace Q484.Height.SigmaExtension
variable {A L : Type} [AddCommGroup A] [Field L] (E : SigmaExtension A L)

@[simp] theorem zero_right (a b : A) : E.μ a 0 b = 0 := (E.symm a 0 b).trans (E.zero a b)

@[ext] structure Point (E : SigmaExtension A L) (b : A) where
  base : A
  value : Additive Lˣ

instance (b : A) : Add (E.Point b) where
  add x y := ⟨x.base + y.base, x.value + y.value + E.μ x.base y.base b⟩

instance (b : A) : Zero (E.Point b) where
  zero := ⟨0,0⟩

instance (b : A) : Neg (E.Point b) where
  neg x := ⟨-x.base, -x.value - E.μ (-x.base) x.base b⟩

variable {E} {b : A}

@[simp] theorem add_base (x y : E.Point b) : (x+y).base = x.base + y.base := rfl
@[simp] theorem add_value (x y : E.Point b) :
    (x+y).value = x.value + y.value + E.μ x.base y.base b := rfl
@[simp] theorem zero_base : (0 : E.Point b).base = 0 := rfl
@[simp] theorem zero_value : (0 : E.Point b).value = 0 := rfl
@[simp] theorem neg_base (x : E.Point b) : (-x).base = -x.base := rfl
@[simp] theorem neg_value (x : E.Point b) : (-x).value = -x.value - E.μ (-x.base) x.base b := rfl

variable (E)
instance (b : A) : AddCommGroup (E.Point b) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by
    ext
    · simp [add_assoc]
    · simp only [add_value,add_base]
      rw [add_right_comm (x.value + y.value) _ z.value,
        add_assoc _ (E.μ _ _ _), E.assoc]
      abel
  zero_add x := by ext <;> simp [E.zero]
  add_zero x := by ext <;> simp
  neg_add_cancel x := by
    apply Point.ext
    · simp
    · simp only [add_value, neg_value, neg_base, zero_value]; abel
  add_comm x y := by ext <;> simp [add_comm x.base y.base, add_comm x.value y.value, E.symm x.base y.base]

def projection (b : A) : E.Point b →+ A :=
  AddMonoidHom.mk' Point.base (fun _ _ => rfl)

def unitMap (b : A) : Additive Lˣ →+ E.Point b :=
  AddMonoidHom.mk' (fun m => ⟨0,m⟩) (by
    intro x y
    apply Point.ext
    · exact (zero_add _).symm
    · change x + y = x + y + E.μ 0 0 b
      rw [E.zero,add_zero])

def trivial : E.Point 0 →+ Additive Lˣ :=
  AddMonoidHom.mk' Point.value (fun x y => by rw [add_value, E.axis, add_zero])

def second (a b c : A) (h : a+b=c) :
    baerFibre (E.projection a) (E.projection b) →+ E.Point c :=
  AddMonoidHom.mk' (fun z => ⟨z.val.1.base,
    z.val.1.value + z.val.2.value + E.μ a b z.val.1.base⟩) (by
    intro z w
    apply Point.ext
    · rfl
    · have hz : z.val.1.base = z.val.2.base := z.property
      have hw : w.val.1.base = w.val.2.base := w.property
      change (z.val.1+w.val.1).value + (z.val.2+w.val.2).value + E.μ a b (z.val.1+w.val.1).base =
        (z.val.1.value + z.val.2.value + E.μ a b z.val.1.base) +
        (w.val.1.value + w.val.2.value + E.μ a b w.val.1.base) + E.μ z.val.1.base w.val.1.base c
      simp only [add_value, add_base, ← hz, ← hw, ← h]
      rw [show E.μ a b (z.val.1.base + w.val.1.base) = _ from
        eq_sub_of_add_eq' (E.square a b z.val.1.base w.val.1.base)]
      abel)

end Q484.Height.SigmaExtension
