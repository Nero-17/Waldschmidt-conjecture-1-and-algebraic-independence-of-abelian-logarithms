import Q484.HeightDisk.LongUnits
import Q484Recovery144Cond
import Q484Recovery143Cond

namespace Q484.Native1421
open PowerSeries Q484.HeightGrid Q484.HeightDisk

/- Q484Recovery144 (TeX 1956–59) should call n17HPLongScalarUnique at the
division of the two simple zeros, before using the common disk in 1960–69.
The missing N17Torsion and Q484Recovery140 chart must supply A,T,a₁,b₂,
hA,ha,ht,ha₁,ht₁,hb₂ and identify the original s,σ with X*sSeries F,
X*sigmaSeries F. Specialize q,hq,hd to the nonzero chart parameter on
that disk and discharge the field instances there. This conditional lemma
does not identify the torsion chart. The call to hpSeries_common_disk
below uses the very same scalar and denominator units (Recovery143). -/
theorem n17HPLongScalarUnique {K : Type} [NormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (A T : PowerSeries K) (a₁ b₂ : K)
    (hA : constantCoeff A = 1) (ha : ∀ n, ‖coeff n A‖ ≤ 1)
    (ht : UnitBound (p:ℝ) T) (ha₁ : coeff 1 A = -a₁)
    (ht₁ : coeff 1 T = -a₁ / 2) (hb₂ : ‖b₂‖ ≤ 1)
    (q : K) (hq : q ≠ 0) (hd : (p:ℝ)^3 * ‖q‖ < 1) :
    let F := longX A T b₂
    let S := scalarSeries F
    S * (X * sigmaSeries F) = X * sSeries F ∧
    (∀ W : PowerSeries K, W * (X * sigmaSeries F) = X * sSeries F → W = S) ∧
    constantCoeff S = 1 ∧
    (∀ n, ‖coeff n S‖ ≤ ((p:ℝ)^3)^n) ∧
    (∀ n, ‖coeff n S⁻¹‖ ≤ ((p:ℝ)^3)^n) ∧
    q * hValue (sigmaSeries F) q ≠ 0 ∧
    hValue S q = (q * hValue (sSeries F) q) / (q * hValue (sigmaSeries F) q) := by
  intro F S
  obtain ⟨_,_,_,hu,_,hv,_⟩ := longUnits p A T a₁ b₂ hA ha ht ha₁ ht₁ hb₂
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_lt.le
  have hp3 : 0 ≤ (p:ℝ)^3 := by positivity
  have bu : UnitBound ((p:ℝ)^3) (sSeries F) :=
    hu.mono (one_le_pow₀ hp1) (pow_le_pow_right₀ hp1 (by decide : 2 ≤ 3))
  obtain ⟨W,_,unique,hc,bw,bi⟩ := recovery144_divide (sSeries F) (sigmaSeries F)
    bu.1 hv.1 hp3 bu.2 hv.2
  have hn : constantCoeff (sigmaSeries F) ≠ 0 := by rw [hv.1]; exact one_ne_zero
  have prod : S * sigmaSeries F = sSeries F := by
    change sSeries F * (sigmaSeries F)⁻¹ * sigmaSeries F = sSeries F
    rw [mul_assoc, mul_comm (sigmaSeries F)⁻¹, PowerSeries.mul_inv_cancel _ hn, mul_one]
  have sol : S * (X * sigmaSeries F) = X * sSeries F := by
    rw [mul_left_comm, prod]
  have eq : S = W := unique S sol
  subst W
  have hs := hValue_summable (P := S) (A := 1) (fun n => by simpa using bw n) hp3 hd
  have ht' := hValue_summable (P := sigmaSeries F) (A := 1)
    (fun n => by simpa using hv.2 n) hp3 hd
  have val : hValue (sSeries F) q = hValue S q * hValue (sigmaSeries F) q :=
    (congrArg (fun R => hValue R q) prod.symm).trans (hValue_mul hs ht')
  obtain ⟨_,_,_,_,nz,_⟩ := hpSeries_common_disk S (sigmaSeries F) hc hv.1 hp3 bw hv.2 q hd
  have den : q * hValue (sigmaSeries F) q ≠ 0 := by
    apply mul_ne_zero hq
    intro hz
    apply nz
    rw [hValue_mul hs ht',hz,mul_zero]
  refine ⟨sol,unique,hc,bw,bi,den,(eq_div_iff den).mpr ?_⟩
  rw [val,mul_left_comm]

#print axioms n17HPLongScalarUnique
end Q484.Native1421
