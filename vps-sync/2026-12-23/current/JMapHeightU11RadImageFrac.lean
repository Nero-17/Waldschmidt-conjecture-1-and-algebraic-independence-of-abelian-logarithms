import Mathlib

namespace Q484.Mixed

theorem u11RadImageFrac {R K L A : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [CommRing A] [Algebra R A] {t : ℕ} (e : A →ₐ[R] L) (x : Fin t → A)
    (gen : IntermediateField.adjoin K (Set.range (e ∘ x)) = ⊤) :
    IsFractionRing e.range L := by
  letI : FaithfulSMul e.range L :=
    (faithfulSMul_iff_algebraMap_injective e.range L).mpr Subtype.val_injective
  apply IsFractionRing.of_field
  intro z
  have hz : z ∈ IntermediateField.adjoin K (Set.range (e ∘ x)) := by
    rw [gen]
    simp
  have frac : ∃ a b : L, a ∈ e.range ∧ b ∈ e.range ∧ b ≠ 0 ∧ z = a / b := by
    induction hz using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨e (x i), 1, ⟨x i, rfl⟩, one_mem _, one_ne_zero, (div_one _).symm⟩
    | algebraMap y =>
      obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R y
      refine ⟨algebraMap R L a, algebraMap R L b, e.range.algebraMap_mem _,
        e.range.algebraMap_mem _, ?_, ?_⟩
      · rw [IsScalarTower.algebraMap_apply R K L]
        exact (map_ne_zero (algebraMap K L)).mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
          (mem_nonZeroDivisors_iff_ne_zero.mp hb))
      · rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    | add u v _ _ hu hv =>
      obtain ⟨a,b,ha,hb,nb,rfl⟩ := hu
      obtain ⟨c,d,hc,hd,nd,rfl⟩ := hv
      exact ⟨a*d+b*c,b*d,add_mem (mul_mem ha hd) (mul_mem hb hc),
        mul_mem hb hd,mul_ne_zero nb nd,by rw [div_add_div a c nb nd]⟩
    | inv u _ hu =>
      obtain ⟨a,b,ha,hb,nb,rfl⟩ := hu
      by_cases h : a = 0
      · exact ⟨0,1,zero_mem _,one_mem _,one_ne_zero,by simp [h]⟩
      · exact ⟨b,a,hb,ha,h,inv_div _ _⟩
    | mul u v _ _ hu hv =>
      obtain ⟨a,b,ha,hb,nb,rfl⟩ := hu
      obtain ⟨c,d,hc,hd,nd,rfl⟩ := hv
      exact ⟨a*c,b*d,mul_mem ha hc,mul_mem hb hd,mul_ne_zero nb nd,div_mul_div_comm _ _ _ _⟩
  obtain ⟨a,b,ha,hb,_,h⟩ := frac
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,h⟩

end Q484.Mixed
