import Q484.SignedFull.DirectSampledBudget
namespace Q484.Signed.Direct
open Q484.HeightGrid
theorem sampled_residual_divisors {a dw dc dz dout din : ℕ}
    (ha : 0 < a) (hw : 0 < dw) (hc : 0 < dc) (hz : 0 < dz) (ho : 0 < dout) (hi : 0 < din)
    (p n : ℕ) :
    let base := sampledBase a dw dc dz dout din
    let dop := base^(p+1)
    let denom := base^(3+(p+1)*n)
    dw*a^p ∣ dop ∧ dc ∣ dop ∧ 0 < denom ∧ sliceDenom dz dout dop din n ∣ denom := by
  intro base dop denom
  obtain ⟨hpos,da,dw',dc',dz',do',di'⟩ := sampledBase_spec ha hw hc hz ho hi
  refine ⟨?_, dc'.trans (dvd_pow_self base (Nat.succ_ne_zero p)), pow_pos hpos _, ?_⟩
  · unfold dop
    rw [pow_succ']
    exact mul_dvd_mul dw' (pow_dvd_pow_of_dvd da p)
  · unfold denom
    rw [show 3+(p+1)*n = 1+(1+((p+1)*n+1)) by omega]
    exact sliceDenom_dvd (ec := 1) (eo := 1) (ep := p+1) (ei := 1)
      (by simpa only [pow_one] using dz') (by simpa only [pow_one] using do')
      dvd_rfl (by simpa only [pow_one] using di') n
#print axioms sampled_residual_divisors
end Q484.Signed.Direct
