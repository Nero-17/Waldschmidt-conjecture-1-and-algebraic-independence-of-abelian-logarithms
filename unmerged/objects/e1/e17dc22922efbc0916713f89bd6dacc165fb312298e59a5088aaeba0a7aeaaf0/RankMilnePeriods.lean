import Q484.HeightFull.RankMilneLattice
namespace Q484.HeightFull

private theorem periods_not_real (x y : ℂ)
    (span : ∀ z : ℂ, ∃ a b : ℝ, z = a*x + b*y) :
    x ≠ 0 ∧ y/x ≠ star (y/x) := by
  have h : ∀ w : ℂ, (∀ z : ℂ, z * star w = star z * w) → w = 0 := by
    intro w hw
    have h1 := hw 1
    simp only [one_mul,star_one] at h1
    have hi := hw Complex.I
    rw [h1, show star Complex.I = -Complex.I by simp, neg_mul] at hi
    exact (mul_eq_zero.mp (show Complex.I * w = 0 by linear_combination (1/2:ℂ)*hi)).resolve_left Complex.I_ne_zero
  have hx : x ≠ 0 := by
    intro e
    have hy : y = 0 := by
      apply h
      intro z
      obtain ⟨a,b,rfl⟩ := span z
      simp [e,star_mul]
      <;> ring
    obtain ⟨a,b,he⟩ := span 1
    simp [e,hy] at he
  refine ⟨hx,fun hr => hx (h x ?_)⟩
  change y/x = starRingEnd ℂ (y/x) at hr
  rw [map_div₀] at hr
  have hd := (div_eq_div_iff hx ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hx)).mp hr
  change y * star x = star y * x at hd
  intro z
  obtain ⟨a,b,rfl⟩ := span z
  simp only [star_add,star_mul,Complex.star_def,Complex.conj_ofReal] at hd ⊢
  linear_combination (b:ℂ)*hd

theorem rankMilnePeriods {H : Type*} [AddCommGroup H] (Λ : ℤ × ℤ →+ ℂ) (π : ℂ →+ H)
    (h : ∀ z, π z = 0 ↔ ∃ k, Λ k = z)
    (span : ∀ z : ℂ, ∃ a b : ℝ, z = a * Λ (1,0) + b * Λ (0,1)) :
    ∃ η : ℂ, η ≠ star η ∧ ∀ a ∈ rankMilneLattice π, ∃ i j : ℤ, a = (i:ℂ) + (j:ℂ)*η := by
  obtain ⟨hx,hr⟩ := periods_not_real _ _ span
  refine ⟨_,hr,rankMilneLattice_span π _ _ ?_ hx⟩
  have he (i j : ℤ) : Λ (i,j) = (i:ℂ)*Λ (1,0) + (j:ℂ)*Λ (0,1) := by
    have e : (i,j) = i • ((1,0) : ℤ × ℤ) + j • ((0,1) : ℤ × ℤ) := by
      ext <;> simp [zsmul_eq_mul]
    rw [e,map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul]
  intro z
  rw [h]
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨i,j,he i j⟩
  · rintro ⟨i,j,rfl⟩
    exact ⟨(i,j),he i j⟩

#print axioms rankMilnePeriods
end Q484.HeightFull
