import Mathlib

namespace Q484.Height

theorem rankValueAxis {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (exp : ℂ →+ Y) (baseC : X →+ Y) (value : X → ℂ → ℂ) (D : ℂ → ℂ → ℂ)
    (unit : value 0 0 = 1)
    (nz : ∀ y z, exp z = baseC y → value y z ≠ 0)
    (mulValue : ∀ y x z w, exp z = baseC y → exp w = baseC x →
      value (y+x) (z+w) = value y z * value x w * D z w)
    (y u s : X) (z m t : ℂ) (hsum : y = u + s) (hu : baseC u = 0)
    (hs : exp z = baseC s) (axis : value u 0 = m) (sec : value s z = t) :
    value y z = m * t := by
  have h := mulValue 0 s 0 z (by rw [map_zero,map_zero]) hs
  simp only [zero_add,unit,one_mul] at h
  have hd : D 0 z = 1 := mul_left_cancel₀ (nz s z hs) (h.symm.trans (mul_one _).symm)
  have e := mulValue u s 0 z (by rw [map_zero,hu]) hs
  rw [zero_add,hd,mul_one,axis,sec,← hsum] at e
  exact e

#print axioms rankValueAxis
end Q484.Height
