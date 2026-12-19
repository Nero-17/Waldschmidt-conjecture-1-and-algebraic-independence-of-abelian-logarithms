import Q484.HeightComplex.RankRayCancel
namespace Q484.HeightDisk

theorem rankRayGaussScaled {K : Type*} [Field K] {u v s a c e m : K}
    (h : u = v * (s * a / c * e) / (-s*m))
    (hs : s ≠ 0) (r : K) (hr : r ≠ 0) :
    u = v * (r * a / c * e) / (-r*m) := by
  rw [h]
  have cancel (x : K) (hx : x ≠ 0) :
      v * (x * a / c * e) / (-x*m) = v * (a / c * e) / (-m) := by
    rw [show -x*m = x*(-m) by ring,
      show v * (x * a / c * e) = x * (v * (a / c * e)) by ring,
      mul_div_mul_left _ _ hx]
  rw [cancel s hs,cancel r hr]

#print axioms rankRayGaussScaled
end Q484.HeightDisk

