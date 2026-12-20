import Q484.HeightFull.ChosenChordAlgebra
namespace Q484.Signed.Direct
open MvPowerSeries Q484.CrystalFull
noncomputable section
set_option maxHeartbeats 2400000
variable {K : Type} [NormedField K] [CharZero K] {d : ℕ}
    (w : Fin 3 → MvPowerSeries (Fin d) K) (a χ : K) (L : MvPowerSeries (Fin d) K)
def chosenChord : Fin 3 → MvPowerSeries (Fin d) K :=
  ![w 0 - (C χ + L), L^2 - w 1 - C a, -w 2 + 2*L*(w 1 - (L^2 - w 1 - C a))]

theorem chosenChordInvariant (b c : K) (u : Fin d → Fin 2 → K)
    (hw : jetInvariantAt ![w 1,w 2,w 0] c u)
    (hne : constantCoeff (w 1) ≠ a)
    (hs : 2*(w 1-C a)*L = w 2-C b)
    (he : constantCoeff (w 2)^2 - 4*constantCoeff (w 1)^3 + 2*c*constantCoeff (w 1) =
      b^2 - 4*a^3 + 2*c*a) :
    let z := chosenChord w a χ L
    jetInvariantAt ![z 1,z 2,z 0] c u := by
  have dn (j : Fin d) (n : ℕ) [n.AtLeastTwo] : pderiv j (OfNat.ofNat n : MvPowerSeries (Fin d) K) = 0 := Derivation.map_natCast _ n
  have hx (j) : pderiv j (w 1) = w 2*C (u j 0) := hw.1 j
  have hy (j) : pderiv j (w 2) = (6*w 1^2-C c)*C (u j 0) := hw.2.1 j
  have hz (j) : pderiv j (w 0) = w 1*C (u j 0)+C (u j 1) := hw.2.2 j
  have hne' : w 1 ≠ C a := fun h => hne (by rw [h,constantCoeff_C])
  have hh : w 2^2 - 4*w 1^3 + 2*C c*w 1 = C b^2 - 4*C a^3 + 2*C c*C a := by
    refine (chosenChordConstant _ ?_).trans ?_
    · intro j
      simp only [pow_succ,pow_zero,mul_one,map_add,map_sub,Derivation.leibniz,
        smul_eq_mul,pderiv_C,hx,hy,dn]
      ring
    · simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,constantCoeff_C,he]
  have hr := chosenChordRelation _ _ _ _ _ _ hne' hs hh
  have hl (j) : pderiv j L = (2*w 1+C a-L^2)*C (u j 0) := by
    have ht := congrArg (pderiv j) hs
    simp only [map_sub,Derivation.leibniz,smul_eq_mul,pderiv_C,hx,hy,dn] at ht
    apply mul_left_cancel₀ (mul_ne_zero (show (2:MvPowerSeries (Fin d) K) ≠ 0 by norm_num)
      (sub_ne_zero.mpr hne'))
    linear_combination ht - C (u j 0)*hr
  refine ⟨?_,?_,?_⟩ <;> intro j <;>
    simp [chosenChord,pow_two,map_add,map_sub,Derivation.leibniz,smul_eq_mul,pderiv_C,hx,hy,hz,hl]
  · ring
  · linear_combination 2*C (u j 0)*hr
  · ring
#print axioms chosenChordInvariant
end
end Q484.Signed.Direct

