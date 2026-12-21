import JResumeN28Two

namespace Q484.N28
variable {K : Type*} [NormedField K] [CharZero K]

def longB2 (c : Fin 5 → K) : K := c 0 ^ 2 + 4 * c 1
def longB4 (c : Fin 5 → K) : K := 2 * c 3 + c 0 * c 2
def longB6 (c : Fin 5 → K) : K := c 2 ^ 2 + 4 * c 4
def longB8 (c : Fin 5 → K) : K :=
  c 0 ^ 2 * c 4 + 4 * c 1 * c 4 - c 0 * c 2 * c 3 +
    c 1 * c 2 ^ 2 - c 3 ^ 2
def longDelta (c : Fin 5 → K) : K :=
  -(longB2 c)^2 * longB8 c - 8 * (longB4 c)^3 -
    27 * (longB6 c)^2 + 9 * longB2 c * longB4 c * longB6 c

theorem longB8_identity (c : Fin 5 → K) :
    4 * longB8 c = longB2 c * longB6 c - longB4 c ^ 2 := by
  unfold longB2 longB4 longB6 longB8
  ring

set_option maxHeartbeats 1200000 in
theorem longDelta_change (u r s t z : K) (hu : u ≠ 0) :
    longDelta (longCoeff u r s t z) = longDisc u z := by
  have h2 : longB2 (longCoeff u r s t z) =
      4 * (3*r - (1+z)) / u^2 := by
    simp [longB2, longCoeff]
    field_simp <;> ring
  have h4 : longB4 (longCoeff u r s t z) =
      2 * (3*r^2 - 2*(1+z)*r + z) / u^4 := by
    simp [longB4, longCoeff]
    field_simp <;> ring
  have h6 : longB6 (longCoeff u r s t z) =
      4 * (r*(r-1)*(r-z)) / u^6 := by
    simp [longB6, longCoeff]
    field_simp <;> ring
  have h8 : longB8 (longCoeff u r s t z) =
      (longB2 (longCoeff u r s t z) * longB6 (longCoeff u r s t z) -
        longB4 (longCoeff u r s t z)^2) / 4 := by
    apply (eq_div_iff (by norm_num : (4 : K) ≠ 0)).mpr
    rw [mul_comm]
    exact longB8_identity _
  unfold longDelta longDisc
  rw [h8, h2, h4, h6]
  field_simp <;> ring

theorem longModelDiskAtTwo [CompleteSpace K]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (hp : ‖(2 : K)‖ < 1)
    (a e u r s t : K) (hu : u ≠ 0)
    (hint : ∀ i, ‖longCoeff u r s t a i‖ ≤ 1)
    (hunit : ‖longDelta (longCoeff u r s t a)‖ = 1) : InitializedDisk a e u r s t := by
  rw [longDelta_change u r s t a hu] at hunit
  exact initializedDiskAtTwo ultra hp a e u r s t hint hunit

end Q484.N28
