import Mathlib

namespace Q484.Height
open NumberField IsLocalRing

theorem dvr_fibre_arithmetic {K O : Type*} [Field K] [NumberField K]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {l : ℕ} (hl : l.Prime) (v : Ideal (𝓞 K)) [hv : v.IsMaximal]
    (hvq : v.LiesOver (Ideal.span {(l : ℤ)}))
    (base : 𝓞 K →+* O) (he : Ideal.map base v = maximalIdeal O) :
    CharP (ResidueField O) l ∧ v = Ideal.comap base (maximalIdeal O) ∧
      ∃ x ∈ v, base x ∉ maximalIdeal O ^ 2 := by
  have hle := Ideal.map_le_iff_le_comap.mp he.le
  have hlv : (l : 𝓞 K) ∈ v := by
    have hm : (l : ℤ) ∈ Ideal.span {(l : ℤ)} := Ideal.subset_span rfl
    rw [hvq.1] at hm
    change algebraMap ℤ (𝓞 K) (l : ℤ) ∈ v at hm
    simpa using hm
  refine ⟨(CharP.charP_iff_prime_eq_zero hl).mpr ?_,
    hv.eq_of_le (Ideal.comap_isPrime base (maximalIdeal O)).ne_top hle, ?_⟩
  · rw [← map_natCast (residue O), residue_eq_zero_iff, ← map_natCast base]
    exact hle hlv
  · by_contra! h
    have hs := (Ideal.map_le_iff_le_comap.mpr
      (show v ≤ Ideal.comap base (maximalIdeal O ^ 2) from fun x hx => h x hx))
    rw [he] at hs
    have heq : maximalIdeal O ^ 2 = maximalIdeal O := le_antisymm
      (Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0)) hs
    have htwo := IsDiscreteValuationRing.coheight_pow_maximalIdeal O 2
    have hone := IsDiscreteValuationRing.coheight_pow_maximalIdeal O 1
    rw [heq] at htwo
    rw [pow_one, htwo] at hone
    norm_num at hone

#check WittVector.irreducible
#check WittVector.constantCoeff
#check WittVector.constantCoeff_surjective
#check WittVector.ker_constantCoeff
#check IsAdicComplete.henselianLocalRing
#check IsLocalRing.ResidueField.mapEquiv
#check IsLocalRing.ResidueField.lift
#check IsSepClosed.of_equiv
#check IsAlgClosed.of_equiv
end Q484.Height
