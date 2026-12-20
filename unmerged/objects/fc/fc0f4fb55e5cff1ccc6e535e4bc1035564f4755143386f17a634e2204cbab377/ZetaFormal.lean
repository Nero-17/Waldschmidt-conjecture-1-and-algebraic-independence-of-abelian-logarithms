import Q484.HeightDisk.ChordFormal
import Q484.HeightDisk.ChordZetaRing
import Q484.HeightDisk.WeightedLinear
import Q484.HeightDisk.ZetaSeries

namespace Q484.HeightDisk
open PowerSeries
variable {K : Type} [NormedField K] [CharZero K]
set_option maxHeartbeats 2500000

theorem zetaFormal (F : PowerSeries K) (g₂ g₃ a b : K) (ha : a ≠ 0)
    (hb : b ≠ 0) (hne : a^2 ≠ b^2) (h0 : constantCoeff F = 1) (h1 : coeff 1 F = 0)
    (he : (X * derivative F - 2 * F)^2 = 4 * F^3 - C g₂ * X^4 * F - C g₃ * X^6) :
    2*(scaledZeta F (a+b)-scaledZeta F a-scaledZeta F b)*(scaledX F a-scaledX F b) =
      scaledY F a-scaledY F b := by
  let A := scaledX F a
  let B := scaledY F a
  let U := scaledX F b
  let V := scaledY F b
  let Z := scaledX F (a+b)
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
  have hz := chordZetaRing A B U V (C g₂*X^4) (C g₃*X^6) (C a) (C b) M
    (X*derivative M-M) i hs hs' hAU hm hi hm'
  have hch : (B-V)^2 = 4*(Z+A+U)*(A-U)^2 := (chordFormal F g₂ g₃ a b ha hb hne h0 he).1
  change M*(A-U)=B-V at hm
  have hi2 : 4*i^2=1 := by linear_combination (2*i+1)*hi
  have hmz : M^2*i^2-A-U = Z := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hAU))
    rw [← hm,mul_pow] at hch
    linear_combination i^2*hch + (Z+A+U)*(A-U)^2*hi2
  rw [hmz] at hz
  have lx (t : K) : coeff 1 (scaledX F t) = 0 := by
    rw [scaledX,coeff_C_mul,coeff_rescale,h1,mul_zero,mul_zero]
  have ly (t : K) : coeff 1 (scaledY F t) = 0 := by
    rw [scaledY,coeff_C_mul,coeff_rescale,ySeries_one F h1,mul_zero,mul_zero]
  have hne' : constantCoeff A ≠ constantCoeff U := by
    change constantCoeff (scaledX F a) ≠ constantCoeff (scaledX F b)
    rw [hA,hU]
    simpa only [one_div,ne_eq,inv_inj] using hne
  have hl : coeff 1 M = 0 := weightedLinear A B U V (lx a) (ly a) (lx b) (ly b) hne'
  have hM : 2*(scaledZeta F (a+b)-scaledZeta F a-scaledZeta F b) = M := by
    apply sub_eq_zero.mp
    apply weightedLinear_unique
    · simp only [map_sub,two_mul,map_add,scaledZeta_linear,hl,sub_zero,add_zero]
    · have h₁ := scaledZeta_eq F a ha h0 h1
      have h₂ := scaledZeta_eq F b hb h0 h1
      have h₃ := scaledZeta_eq F (a+b) hab h0 h1
      rw [map_add] at h₃
      simp only [two_mul,map_add,map_sub]
      unfold Z A U at hz
      linear_combination 2*h₃-2*h₁-2*h₂-hz
  rw [hM]
  exact hm

#print axioms zetaFormal
end Q484.HeightDisk
