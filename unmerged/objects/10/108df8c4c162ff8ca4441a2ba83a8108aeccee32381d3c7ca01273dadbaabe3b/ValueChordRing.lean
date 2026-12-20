import Q484.HeightDisk.ValueRing

namespace Q484.HeightDisk
open Q484.HeightGrid
variable {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K]

theorem valueChordRing (A B U V Z D : PowerSeries K)
    (hA : A ∈ valueRing (1 : K)) (hB : B ∈ valueRing (1 : K))
    (hU : U ∈ valueRing (1 : K)) (hV : V ∈ valueRing (1 : K))
    (hZ : Z ∈ valueRing (1 : K)) (hD : D ∈ valueRing (1 : K))
    (hx : (B-V)^2 = 4*(Z+A+U)*(A-U)^2)
    (hy : (D+B)*(A-U) = (B-V)*(A-Z))
    (hne : hValue A 1 ≠ hValue U 1) :
    let m := (hValue B 1 - hValue V 1) / (hValue A 1 - hValue U 1)
    hValue Z 1 = m^2/4 - hValue A 1 - hValue U 1 ∧
    hValue D 1 = -hValue B 1 + m*(hValue A 1 - hValue Z 1) := by
  let a : valueRing (1 : K) := ⟨A,hA⟩
  let b : valueRing (1 : K) := ⟨B,hB⟩
  let u : valueRing (1 : K) := ⟨U,hU⟩
  let v : valueRing (1 : K) := ⟨V,hV⟩
  let z : valueRing (1 : K) := ⟨Z,hZ⟩
  let d : valueRing (1 : K) := ⟨D,hD⟩
  have ex : (b-v)^2 = 4*(z+a+u)*(a-u)^2 := by
    apply Subtype.ext
    have e4 : ((4 : valueRing (1 : K)) : PowerSeries K) = 4 := map_ofNat (valueRing (1 : K)).subtype 4
    simpa [a,b,u,v,z,e4] using hx
  have ey : (d+b)*(a-u) = (b-v)*(a-z) := Subtype.ext hy
  have fx := congrArg (valueHom (1 : K)) ex
  have fy := congrArg (valueHom (1 : K)) ey
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at fx fy
  change (hValue B 1 - hValue V 1)^2 =
    4*(hValue Z 1 + hValue A 1 + hValue U 1)*(hValue A 1 - hValue U 1)^2 at fx
  change (hValue D 1 + hValue B 1)*(hValue A 1 - hValue U 1) =
    (hValue B 1 - hValue V 1)*(hValue A 1 - hValue Z 1) at fy
  have hn := sub_ne_zero.mpr hne
  dsimp only
  constructor
  · rw [div_pow, fx, mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)]
    ring
  · rw [div_mul_eq_mul_div, ← fy, mul_div_cancel_right₀ _ hn]
    ring

#print axioms valueChordRing
end Q484.HeightDisk


