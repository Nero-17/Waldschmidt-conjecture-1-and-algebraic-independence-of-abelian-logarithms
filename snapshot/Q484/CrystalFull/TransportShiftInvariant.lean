import Q484.CrystalFull.TransportShortConnection

namespace Q484.CrystalFull
open WeierstrassCurve
variable {S : Type*} [CommRing S] [Algebra ℚ S]

theorem transportShift_invariant (E : WeierstrassCurve S)
    (c A B x U V : S) (hc : 12*c = E.b₂) (ha : A = 12*c^2-2*E.b₄)
    (hb : B = 4*c^3-A*c-E.b₆) (hx : 12*x = E.b₂) (hu : 12*U = E.c₄)
    (hv : 216*V = E.c₆) : c = x ∧ A = U ∧ B = V := by
  have u : IsUnit (12:S) := by
    simpa only [map_ofNat] using (show IsUnit (12:ℚ) from
      isUnit_iff_ne_zero.mpr (by norm_num)).map (algebraMap ℚ S)
  have v : IsUnit (216:S) := by
    simpa only [map_ofNat] using (show IsUnit (216:ℚ) from
      isUnit_iff_ne_zero.mpr (by norm_num)).map (algebraMap ℚ S)
  refine ⟨u.mul_left_cancel (hc.trans hx.symm),u.mul_left_cancel ?_,v.mul_left_cancel ?_⟩
  · rw [hu,ha,WeierstrassCurve.c₄,← hc]
    ring
  · rw [hv,hb,ha,WeierstrassCurve.c₆,← hc]
    ring

theorem transportShift_invariant_map {R T : Type*} [CommRing R] [CommRing T]
    (E : WeierstrassCurve R) (f : R →+* S) (g : S →+* T) (z : R →+* T)
    (hz : ∀ x, z x = g (f x))
    (c A B : S) (hc : 12*c = f E.b₂) (ha : 12*A = f E.c₄) (hb : 216*B = f E.c₆) :
    12*g c = (E.map z).b₂ ∧ 12*g A = (E.map z).c₄ ∧ 216*g B = (E.map z).c₆ := by
  rw [map_b₂,map_c₄,map_c₆,hz,hz,hz,← hc,← ha,← hb]
  simp [map_ofNat]

end Q484.CrystalFull
