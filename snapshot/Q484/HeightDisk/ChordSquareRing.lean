import Q484.HeightDisk.ChordSquare

namespace Q484.HeightDisk
open PowerSeries

theorem chordSquareRing {R : Type*} [CommRing R] [IsDomain R]
    (g₂ g₃ x y u v m i : R)
    (h : y^2 = 4*x^3-g₂*x-g₃) (h' : v^2 = 4*u^3-g₂*u-g₃) (hne : x ≠ u)
    (hm : m*(x-u) = y-v) (hi : 2*i = 1) :
    let W := m^2*i^2-x-u
    (-y+m*(x-W))^2 = 4*W^3-g₂*W-g₃ := by
  intro W
  have hs : m*(y+v) = 4*(x^2+x*u+u^2)-g₂ := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination (y+v)*hm + h - h'
  have he : 2*m*y = 4*(x^2+x*u+u^2)-g₂ + m^2*(x-u) := by
    linear_combination hs - m*hm
  have hx : 4*(W+x+u) = m^2 := by
    unfold W
    linear_combination m^2*(2*i+1)*hi
  linear_combination h - (x-W)*he + (x-W)*(W-u)*hx

theorem chordSeriesLeading {K : Type*} [Field K] [CharZero K]
    (a b : K) (A B U V : PowerSeries K) (ha : a ≠ 0) (hb : b ≠ 0) (hne : a^2 ≠ b^2)
    (hA : constantCoeff A = 1/a^2) (hB : constantCoeff B = -2/a^3)
    (hU : constantCoeff U = 1/b^2) (hV : constantCoeff V = -2/b^3) :
    let M := (B-V)*(A-U)⁻¹
    A ≠ U ∧ M*(A-U) = B-V ∧
      constantCoeff (M^2*(C ((2:K)⁻¹))^2-A-U) = 1/(a+b)^2 := by
  intro M
  have hd : constantCoeff (A-U) ≠ 0 := by
    rw [map_sub,hA,hU]
    exact sub_ne_zero.mpr (by simpa [one_div] using hne)
  refine ⟨fun h => hd (by rw [h,sub_self,map_zero]), ?_, ?_⟩
  · unfold M
    rw [mul_assoc,mul_comm (A-U)⁻¹,PowerSeries.mul_inv_cancel _ hd,mul_one]
  · unfold M
    simp only [map_sub,map_mul,map_pow,constantCoeff_C,constantCoeff_inv,hA,hB,hU,hV]
    have hi : ((2:K)⁻¹)^2 = (4:K)⁻¹ := by norm_num
    rw [hi]
    simpa only [div_eq_mul_inv] using chordLeading a b ha hb hne

#print axioms chordSquareRing
#print axioms chordSeriesLeading
end Q484.HeightDisk
