import Q484.HeightDisk.LongGroupEquiv
namespace Q484.HeightDisk
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
variable {G : Type} [AddCommGroup G]
set_option maxHeartbeats 900000

theorem longDivision (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (H : AddSubgroup G) (e : parameterDisk p K ≃+ H) (N : ℕ) (cop : ¬ p ∣ N)
    (Y : G) (small : N • Y ∈ H) (outside : Y ∉ H) :
    ∃! q : parameterDisk p K, N • (Y - (e q).val) = 0 ∧ Y - (e q).val ≠ 0 := by
  have hu : ‖(N:K)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) N,norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr cop)
  have hn : (N:K) ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  let r := e.symm ⟨N • Y,small⟩
  let q : parameterDisk p K := ⟨r.val / (N:K),by
    change ‖r.val / (N:K)‖ ≤ ((p:ℝ)^6)⁻¹
    rw [norm_div,hu,div_one]
    exact r.property⟩
  have hq : N • q = r := by
    apply Subtype.ext
    change N • (r.val / (N:K)) = r.val
    rw [nsmul_eq_mul,mul_div_cancel₀ _ hn]
  have hy : N • (e q).val = N • Y := by
    change (N • e q).val = _
    rw [← map_nsmul,hq]
    simp [r]
  refine ⟨q,⟨by rw [smul_sub,hy,sub_self],fun h => outside ((sub_eq_zero.mp h).symm ▸ (e q).property)⟩,?_⟩
  intro z hz
  have eq := hz.1
  rw [smul_sub,sub_eq_zero,← hy] at eq
  have h : N • z = N • q := by
    apply e.injective
    rw [map_nsmul,map_nsmul]
    exact Subtype.ext eq.symm
  apply Subtype.ext
  have k : N • z.val = N • q.val := congrArg Subtype.val h
  simp only [nsmul_eq_mul] at k
  exact mul_left_cancel₀ hn k
#print axioms longDivision
end Q484.HeightDisk
