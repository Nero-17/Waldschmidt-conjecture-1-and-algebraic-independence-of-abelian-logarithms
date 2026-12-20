import Q484.HeightDisk.ValueRing

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K]

theorem valueZetaRing {A B U V Z H J : PowerSeries K}
    (hA : A ∈ valueRing 1) (hB : B ∈ valueRing 1)
    (hU : U ∈ valueRing 1) (hV : V ∈ valueRing 1)
    (hZ : Z ∈ valueRing 1) (hH : H ∈ valueRing 1) (hJ : J ∈ valueRing 1)
    (he : 2 * (Z - H - J) * (A - U) = B - V)
    (hne : hValue A 1 ≠ hValue U 1) :
    hValue Z 1 = hValue H 1 + hValue J 1 +
      (hValue B 1 - hValue V 1) / (2 * (hValue A 1 - hValue U 1)) := by
  have hr : (2 : valueRing (1 : K)) * (⟨Z,hZ⟩ - ⟨H,hH⟩ - ⟨J,hJ⟩) *
      (⟨A,hA⟩ - ⟨U,hU⟩) = ⟨B,hB⟩ - ⟨V,hV⟩ := by
    apply Subtype.ext
    rw [two_mul] at he
    simpa [two_mul] using he
  have hv := congrArg (valueHom (1 : K)) hr
  simp only [map_mul, map_sub, map_ofNat] at hv
  change 2 * (hValue Z 1 - hValue H 1 - hValue J 1) *
      (hValue A 1 - hValue U 1) = hValue B 1 - hValue V 1 at hv
  rw [← sub_eq_iff_eq_add', eq_div_iff (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hne))]
  linear_combination hv

#print axioms valueZetaRing
end Q484.HeightDisk

