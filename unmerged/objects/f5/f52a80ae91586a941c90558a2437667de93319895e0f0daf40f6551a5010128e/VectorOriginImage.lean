import Mathlib

namespace Q484.HeightFull
theorem vectorOriginImage {K F R V : Type*} [Field K] [Field F] [CommRing R] [CommRing V]
    [Algebra K F] [Algebra K R] [Algebra K V] [Algebra R V] [IsScalarTower K R V]
    (s w h : R) [IsLocalization.Away h V]
    (gen : Algebra.adjoin K ({s,w} : Set R) = ⊤) (j : V →ₐ[K] F) :
    ∀ z, z ∈ Algebra.adjoin K ({j (algebraMap R V s),j (algebraMap R V w),
      (j (algebraMap R V h))⁻¹} : Set F) ↔ ∃ v, j v = z := by
  let φ := j.comp (IsScalarTower.toAlgHom K R V)
  let S := Algebra.adjoin K ({φ s,φ w,(φ h)⁻¹} : Set F)
  have unit : IsUnit (algebraMap R V h) :=
    IsLocalization.map_units V (⟨h,1,pow_one h⟩ : Submonoid.powers h)
  have ne : φ h ≠ 0 := (unit.map j).ne_zero
  have mem : ∀ r, φ r ∈ S := by
    have le : Algebra.adjoin K ({s,w} : Set R) ≤ S.comap φ := by
      apply Algebra.adjoin_le
      intro x hx
      change φ x ∈ S
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl <;> exact Algebra.subset_adjoin (by simp)
    rw [gen] at le
    exact fun r => le (Algebra.mem_top)
  intro z
  change z ∈ S ↔ z ∈ j.range
  constructor
  · suffices S ≤ j.range from fun hz => this hz
    apply Algebra.adjoin_le
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨algebraMap R V s,rfl⟩
    · exact ⟨algebraMap R V w,rfl⟩
    · obtain ⟨v,hv⟩ := unit.exists_right_inv
      exact ⟨v,inv_eq_of_mul_eq_one_right (show φ h * j v = 1 from
        (map_mul j _ _).symm.trans ((congrArg j hv).trans (map_one j))) |>.symm⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj h v
    have e : j v * φ h ^ n = φ a := by
      change j v * j (algebraMap R V h) ^ n = j (algebraMap R V a)
      rw [← map_pow,← map_mul,ha]
    have hi : (φ h)⁻¹ ∈ S := Algebra.subset_adjoin (by simp)
    have m := S.mul_mem (mem a) (S.pow_mem hi n)
    rw [← e,mul_assoc,← mul_pow,mul_inv_cancel₀ ne,one_pow,mul_one] at m
    exact m

#print axioms vectorOriginImage
end Q484.HeightFull
