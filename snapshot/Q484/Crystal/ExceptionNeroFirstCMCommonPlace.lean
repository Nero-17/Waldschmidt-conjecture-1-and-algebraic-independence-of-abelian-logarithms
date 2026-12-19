import Q484.Crystal.ExceptionNeroFirstCMShiftCurveN7
open IsLocalRing
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 1200000

theorem firstCMCommonPlace {F L K : Type} [Field F] [Field L] [Field K]
    [Algebra F L] [CharZero K] (BV : ValuationSubring L) [CharP (ResidueField BV) 3]
    (σ : F →+* K) (lift : L →+* K) (hlift : ∀ a, lift (algebraMap F L a) = σ a)
    (w : F) (hw : w ^ 2 = -3) :
    ∃ u : BV, u ^ 3 = 1 ∧
      (lift (u : L)) ^ 2 + lift (u : L) + 1 = 0 ∧ σ w = 1 + 2 * lift (u : L) ^ 2 ∧
      (firstCMCurve u).map (residue BV) = ⟨0,0,0,-1,0⟩ ∧
      ∀ X : BV, residue BV (u^2 * (X+1)) = residue BV X + 1 := by
  let v := algebraMap F L ((-w-1)/2)
  have hp : (σ w)^2 = -3 := by rw [← map_pow,hw,map_neg,map_ofNat]
  have hv : lift v = (-σ w-1)/2 := by
    unfold v
    rw [hlift, map_div₀, map_sub, map_neg, map_one, map_ofNat]
  have hz : (lift v)^2 + lift v + 1 = 0 := by
    rw [hv]
    linear_combination hp / 4
  have h3 : v ^ 3 = 1 := by
    apply lift.injective
    rw [map_pow, map_one]
    linear_combination (lift v - 1) * hz
  have hm : v ∈ BV := by
    rcases BV.mem_or_inv_mem v with h | h
    · exact h
    · have hi : (v⁻¹)^2 = v := by
        rw [inv_pow]
        apply inv_eq_of_mul_eq_one_right
        linear_combination h3
      have hh := BV.pow_mem h 2
      rw [hi] at hh
      exact hh
  let u : BV := ⟨v,hm⟩
  have hu : u^3 = 1 := by
    apply Subtype.ext
    exact h3
  refine ⟨u,hu,hz,?_,firstCMCurveRed (residue BV) u hu⟩
  change σ w = 1 + 2 * (lift v)^2
  rw [hv]
  linear_combination -hp / 2

#print axioms firstCMCommonPlace
end Q484.Crystal.NeroFirstCopy
