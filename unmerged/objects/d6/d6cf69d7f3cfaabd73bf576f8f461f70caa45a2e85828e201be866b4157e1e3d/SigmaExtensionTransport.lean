import Q484.HeightFull.SigmaExtensionFrame
import Q484.HeightFull.PointTransport

namespace Q484.Height.SigmaExtension
variable {A L : Type} [AddCommGroup A] [Field L] (E : SigmaExtension A L)
  (Γ : Type) [Group Γ] [DistribMulAction Γ A] [DistribMulAction Γ (Additive Lˣ)]
  (equiv : ∀ (g : Γ) a b c, E.μ (g • a) (g • b) (g • c) = g • E.μ a b c)

def action (g : Γ) (a : A) : E.Point a →+ E.Point (g • a) :=
  AddMonoidHom.mk' (fun x => ⟨g • x.base, g • x.value⟩) (by
    intro x y
    apply Point.ext
    · exact smul_add g x.base y.base
    · change g • (x.value + y.value + E.μ x.base y.base a) =
        g • x.value + g • y.value + E.μ (g • x.base) (g • y.base) (g • a)
      rw [smul_add, smul_add, equiv])

include equiv in
theorem correction_action (n : ℕ) (g : Γ) (a x : A) :
    E.correction n (g • a) (g • x) = g • E.correction n a x := by
  induction n with
  | zero => exact (smul_zero g).symm
  | succ n ih =>
    rw [correction, correction, ih, smul_comm n g a, equiv, smul_add]

def transport : E.model.Transport Γ where
  act := E.action Γ equiv
  base _ _ _ := rfl
  scalar g a m := Point.ext (smul_zero g) rfl
  toric n g t y := by
    let x : E.Point t.val := y
    change n • (g • x.value) + E.correction n (g • t.val) (g • x.base) =
      g • (n • x.value + E.correction n t.val x.base)
    rw [smul_comm n g, E.correction_action Γ equiv, smul_add]

theorem transport_power (n : ℕ) (g : Γ) (a b : A) (h : n • a = b) (x : E.model.H a) :
    (E.transport Γ equiv).act g b (E.model.power n a b h x) =
      E.model.power n (g • a) (g • b) (by rw [smul_comm n g, h])
        ((E.transport Γ equiv).act g a x) := by
  let y : E.Point a := x
  apply Point.ext
  · rfl
  · change g • (n • y.value + E.correction n a y.base) =
      n • (g • y.value) + E.correction n (g • a) (g • y.base)
    rw [smul_comm n g, E.correction_action Γ equiv, smul_add]

end Q484.Height.SigmaExtension
