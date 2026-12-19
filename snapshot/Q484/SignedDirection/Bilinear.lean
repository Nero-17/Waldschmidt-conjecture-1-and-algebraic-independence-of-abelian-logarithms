import Q484.Height.BernardiUniqueGlobal

namespace Q484.Signed
open Q484.Height

variable {G K : Type*} [AddCommGroup G] [Field K] [CharZero K]
    {b h : G → K}

/-- The normalized Bernardi height gives a biadditive pairing before rationalization. -/
def bernardiPolarHom (hh : BernardiNormalized b h) : G →+ G →+ K where
  toFun x :=
    { toFun := heightPolar h x
      map_zero' := by
        have e := hh.polar.2.2.1 x 0 0
        rw [zero_add] at e
        exact (add_left_cancel ((add_zero _).trans e)).symm
      map_add' := hh.polar.2.2.1 x }
  map_zero' := by
    ext y
    change heightPolar h 0 y = 0
    have e := hh.polar.2.1 0 0 y
    rw [zero_add] at e
    exact (add_left_cancel ((add_zero _).trans e)).symm
  map_add' x y := by
    ext z
    exact hh.polar.2.1 x y z

@[simp] theorem bernardiPolarHom_apply (hh : BernardiNormalized b h) (x y : G) :
    bernardiPolarHom hh x y = heightPolar h x y := rfl

theorem bernardiPolarHom_symm (hh : BernardiNormalized b h) (x y : G) :
    bernardiPolarHom hh x y = bernardiPolarHom hh y x := hh.polar.1 x y

theorem bernardiPolarHom_diag (hh : BernardiNormalized b h) (x : G) :
    bernardiPolarHom hh x x = h x := hh.polar.2.2.2 x

#print axioms bernardiPolarHom
end Q484.Signed
