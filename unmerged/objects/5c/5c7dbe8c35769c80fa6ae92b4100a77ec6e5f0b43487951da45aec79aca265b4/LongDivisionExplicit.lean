import Q484.HeightFull.LongDivision
namespace Q484.HeightDisk
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
variable {G : Type} [AddCommGroup G]
variable (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (N : ℕ) (cop : ¬ p ∣ N) (r : parameterDisk p K)

include cop hp in
theorem longDivisionNorm (m : ℕ) :
    ‖(m:K)*r.val/(N:K)‖ = ‖(m:K)‖ * ‖r.val‖ ∧
    ‖(m:K)*r.val/(N:K)‖ ≤ ‖r.val‖ := by
  have hu : ‖(N:K)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) N,norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr cop)
  rw [norm_div,hu,div_one,norm_mul]
  exact ⟨rfl,mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K m)⟩

noncomputable def longDivisionParam (m : ℕ) : parameterDisk p K :=
  ⟨(m:K)*r.val/(N:K), (longDivisionNorm p N cop r m).2.trans r.property⟩

theorem longDivisionParam_add (m n : ℕ) :
    longDivisionParam p N cop r (m+n) =
      longDivisionParam p N cop r m + longDivisionParam p N cop r n := by
  apply Subtype.ext
  change ((m+n : ℕ):K)*r.val/(N:K) = (m:K)*r.val/(N:K)+(n:K)*r.val/(N:K)
  rw [Nat.cast_add,add_mul,add_div]

theorem longDivisionExplicit (H : AddSubgroup G) (e : parameterDisk p K ≃+ H)
    (m : ℕ) (Y : G) (eq : N • Y = m • (e r).val) (outside : Y ∉ H) :
    let q := longDivisionParam p N cop r m
    q.val = (m:K)*r.val/(N:K) ∧ ‖q.val‖ ≤ ‖r.val‖ ∧
    N • (Y - (e q).val) = 0 ∧ Y - (e q).val ≠ 0 ∧
    ∀ z : parameterDisk p K, N • (Y - (e z).val) = 0 → z = q := by
  intro q
  have hn : (N:K) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => cop (h ▸ dvd_zero p))
  have hq : N • q = m • r := by
    apply Subtype.ext
    change N • ((m:K)*r.val/(N:K)) = m • r.val
    rw [nsmul_eq_mul,nsmul_eq_mul,mul_div_cancel₀ _ hn]
  have hy : N • (e q).val = N • Y := by
    change (N • e q).val = _
    rw [← map_nsmul,hq,map_nsmul,eq]
    rfl
  refine ⟨rfl,(longDivisionNorm p N cop r m).2,by rw [smul_sub,hy,sub_self],
    fun h => outside ((sub_eq_zero.mp h).symm ▸ (e q).property),?_⟩
  intro z hz
  rw [smul_sub,sub_eq_zero,← hy] at hz
  have h : N • z = N • q := by
    apply e.injective
    rw [map_nsmul,map_nsmul]
    exact Subtype.ext hz.symm
  apply Subtype.ext
  have k : N • z.val = N • q.val := congrArg Subtype.val h
  simp only [nsmul_eq_mul] at k
  exact mul_left_cancel₀ hn k
#print axioms longDivisionExplicit
#print axioms longDivisionParam_add
end Q484.HeightDisk
