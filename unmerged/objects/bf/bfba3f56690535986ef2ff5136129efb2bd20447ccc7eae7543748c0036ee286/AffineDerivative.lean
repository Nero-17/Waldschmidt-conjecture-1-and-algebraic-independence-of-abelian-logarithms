import Mathlib

namespace Q484.HeightDisk
variable {K : Type*} [NontriviallyNormedField K] [CharZero K]

omit [CharZero K] in
theorem affineDerivative {F : K → K} {q D : K} (hq : q ≠ 0)
    (hf : HasDerivAt F D q) (b₂ : K) :
    HasDerivAt (fun z => F z / z^2 - b₂/12) ((q*D - 2*F q)/q^3) q := by
  convert (hf.div ((hasDerivAt_id' q).pow 2) (pow_ne_zero 2 hq)).sub_const (b₂/12) using 1
  norm_num
  field_simp


theorem affineDerivative_long {F : K → K} {q D Y : K} (hq : q ≠ 0)
    (hf : HasDerivAt F D q) (E : WeierstrassCurve K)
    (hY : Y = F q - q*D/2) :
    let x := F q / q^2 - E.b₂/12
    let y := (-2*Y/q^3 - E.a₁*x - E.a₃)/2
    HasDerivAt (fun z => F z / z^2 - E.b₂/12) (2*y + E.a₁*x + E.a₃) q := by
  dsimp only
  convert affineDerivative hq hf E.b₂ using 1
  rw [hY]
  ring

#print axioms affineDerivative_long
end Q484.HeightDisk

