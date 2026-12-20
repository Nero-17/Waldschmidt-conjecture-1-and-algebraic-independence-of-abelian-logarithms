import Q484.HeightDisk.WeightedUnique
import Q484.HeightDisk.ChordVelocityRing
import Q484.HeightDisk.ChordSquareRing
import Q484.HeightDisk.WeightedSeries
import Q484.HeightDisk.ScaledXY

namespace Q484.HeightDisk
open PowerSeries
variable {K : Type} [NormedField K] [CharZero K]
set_option maxHeartbeats 2400000

theorem chordFormal (F : PowerSeries K) (g₂ g₃ a b : K) (ha : a ≠ 0)
    (hb : b ≠ 0) (hne : a^2 ≠ b^2) (h0 : constantCoeff F = 1)
    (he : (X * derivative F - 2 * F)^2 = 4 * F^3 - C g₂ * X^4 * F - C g₃ * X^6) :
    let A := scaledX F a
    let B := scaledY F a
    let U := scaledX F b
    let V := scaledY F b
    let Z := scaledX F (a+b)
    let D := scaledY F (a+b)
    (B-V)^2=4*(Z+A+U)*(A-U)^2 ∧ (D+B)*(A-U)=(B-V)*(A-Z) := by
  intro A B U V Z D
  have hab : a+b ≠ 0 := by
    intro h
    apply hne
    linear_combination (a-b)*h
  obtain ⟨hA,hB,hd,hs⟩ := scaledXY ha h0 he
  obtain ⟨hU,hV,hd',hs'⟩ := scaledXY hb h0 he
  obtain ⟨hZ,_,hdz,hsz⟩ := scaledXY hab h0 he
  have hnB : B ≠ 0 := by
    intro h
    have := hB.symm.trans (congrArg constantCoeff h)
    rw [map_zero] at this
    exact div_ne_zero (by norm_num) (pow_ne_zero 3 ha) this
  have hnV : V ≠ 0 := by
    intro h
    have := hV.symm.trans (congrArg constantCoeff h)
    rw [map_zero] at this
    exact div_ne_zero (by norm_num) (pow_ne_zero 3 hb) this
  let M := (B-V)*(A-U)⁻¹
  let i := C (2:K)⁻¹
  have hi : 2*i=1 := by
    unfold i
    rw [← map_ofNat (C : K →+* PowerSeries K) 2,← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
  obtain ⟨hAU,hm,hc⟩ := chordSeriesLeading a b A B U V ha hb hne hA hB hU hV
  have hm' := weightedSlope A B U V M hm
  change X*derivative A-2*A=C a*B at hd
  change X*derivative U-2*U=C b*V at hd'
  rw [weightedY A B g₂ g₃ a hnB hd hs,weightedY U V g₂ g₃ b hnV hd' hs',hd,hd'] at hm'
  letI : CharZero (PowerSeries K) := ⟨fun m n h => by
    have hh := congrArg constantCoeff h
    simpa only [map_natCast,Nat.cast_inj] using hh⟩
  have hv := chordVelocityRing A B U V (C g₂*X^4) (C g₃*X^6) (C a) (C b) M
    (X*derivative M-M) i hs hs' hAU hm hi hm'
  have hsq := chordSquareRing (C g₂*X^4) (C g₃*X^6) A B U V M i hs hs' hAU hm hi
  have hw : X*derivative (M^2*i^2-A-U)-2*(M^2*i^2-A-U) =
      C (a+b)*(-B+M*(A-(M^2*i^2-A-U))) := by
    rw [weightedChord A U M i hi derivative_C,hd,hd',map_add,hv]
  obtain ⟨hx,hy⟩ := weightedUnique (a+b) g₂ g₃ Z D _ _ hab hZ hc hdz hsz hw hsq
  change M*(A-U)=B-V at hm
  constructor
  · rw [← hm,hx,mul_pow]
    have hi2 : 4*i^2=1 := by linear_combination (2*i+1)*hi
    linear_combination -M^2*(A-U)^2*hi2
  · change D = -B+M*(A-(M^2*i^2-A-U)) at hy
    change Z = M^2*i^2-A-U at hx
    rw [hy,hx,← hm]
    ring

#print axioms chordFormal
end Q484.HeightDisk



