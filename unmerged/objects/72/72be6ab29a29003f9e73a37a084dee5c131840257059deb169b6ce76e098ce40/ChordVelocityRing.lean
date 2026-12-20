import Q484.HeightDisk.ChordVelocity

namespace Q484.HeightDisk
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

theorem chordVelocityRing (x y u v g₂ g₃ a b m D i : R)
    (hx : y^2 = 4*x^3 - g₂*x - g₃) (hu : v^2 = 4*u^3 - g₂*u - g₃)
    (h : x ≠ u) (hm : m*(x-u) = y-v) (hi : 2*i = 1)
    (hD : D*(x-u) = a*(6*x^2-g₂*i)-b*(6*u^2-g₂*i)-m*(a*y-b*v)) :
    m*D*i-a*y-b*v = (a+b)*(-y+m*(x-(m^2*i^2-x-u))) := by
  let f := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  have hx' := congrArg f hx
  have hu' := congrArg f hu
  have hm' := congrArg f hm
  have hi' := congrArg f hi
  have hD' := congrArg f hD
  apply hf
  simp only [map_mul, map_add, map_neg, map_sub, map_pow, map_ofNat, map_one] at hx' hu' hm' hi' hD' ⊢
  have hn := hf.ne h
  have ht := sub_ne_zero.mpr hn
  have hi2 : f i = 1/2 := (eq_div_iff (by norm_num : (2 : FractionRing R) ≠ 0)).mpr
    (by rw [mul_comm, hi'])
  have he := chordVelocity (f x) (f y) (f u) (f v) (f g₂) (f g₃) (f a) (f b) hx' hu' hn
  dsimp only at he
  rw [← (eq_div_iff ht).mpr hm'] at he
  rw [hi2, show f g₂ * (1/2) = f g₂ / 2 by ring] at hD'
  rw [← (eq_div_iff ht).mpr hD'] at he
  rw [hi2]
  linear_combination he

#print axioms chordVelocityRing
end Q484.HeightDisk
