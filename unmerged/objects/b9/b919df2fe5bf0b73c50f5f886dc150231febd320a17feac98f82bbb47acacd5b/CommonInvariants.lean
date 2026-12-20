import Mathlib

namespace Q484.HeightDisk

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

theorem commonG₂_eq (D : WeierstrassCurve K) :
    D.c₄ / 12 = 2 * (6 * (D.b₂ / 12)^2 - D.b₄) := by
  unfold WeierstrassCurve.c₄
  ring

theorem commonG₃_eq (D : WeierstrassCurve K) :
    D.c₆ / 216 = -8 * (D.b₂ / 12)^3 + 2 * (D.b₂ / 12) * D.b₄ - D.b₆ := by
  unfold WeierstrassCurve.c₆
  ring

theorem commonG₂_map (D : WeierstrassCurve K) (f : K →+* L) :
    f (D.c₄ / 12) = (D.map f).c₄ / 12 := by
  simp [map_ofNat, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.map]

theorem commonG₃_map (D : WeierstrassCurve K) (f : K →+* L) :
    f (D.c₆ / 216) = (D.map f).c₆ / 216 := by
  simp [map_ofNat, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.map]

#print axioms commonG₂_eq
#print axioms commonG₃_eq
#print axioms commonG₂_map
#print axioms commonG₃_map

end Q484.HeightDisk
