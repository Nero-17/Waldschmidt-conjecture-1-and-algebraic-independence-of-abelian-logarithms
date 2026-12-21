import Mathlib

namespace Q484.Crystal.NeroFirstCopy

theorem firstQuadraticBasis {F : Type} [Field F] [CharZero F] (w : F) (hw : w^2 = -3)
    (x : F) (hx : x ∈ IntermediateField.adjoin ℚ ({w} : Set F)) :
    ∃ r s : ℚ, x = (r : F) + (s : F)*w := by
  induction hx using IntermediateField.adjoin_induction with
  | mem a ha =>
    obtain rfl : a = w := ha
    exact ⟨0,1,by simp⟩
  | algebraMap a => exact ⟨a,0,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨r,s,rfl⟩ := ha
    obtain ⟨t,u,rfl⟩ := hb
    exact ⟨r+t,s+u,by push_cast; ring⟩
  | mul a b _ _ ha hb =>
    obtain ⟨r,s,rfl⟩ := ha
    obtain ⟨t,u,rfl⟩ := hb
    refine ⟨r*t-3*s*u,r*u+s*t,?_⟩
    push_cast
    linear_combination (s:F)*u*hw
  | inv a _ ha =>
    obtain ⟨r,s,rfl⟩ := ha
    by_cases hd : r^2+3*s^2 = 0
    · have hr : r = 0 := by nlinarith [sq_nonneg s]
      have hs : s = 0 := by nlinarith [sq_nonneg r]
      exact ⟨0,0,by simp [hr,hs]⟩
    have hd' : (r:F)^2+3*(s:F)^2 ≠ 0 := by exact_mod_cast hd
    refine ⟨r/(r^2+3*s^2),-s/(r^2+3*s^2),?_⟩
    push_cast
    apply inv_eq_of_mul_eq_one_right
    rw [div_mul_eq_mul_div, ← add_div, ← mul_div_assoc, div_eq_iff hd']
    ring_nf
    rw [hw]
    ring

theorem firstQuadraticBar {L : Type} [Field L] [CharZero L] (σ : L →+* ℂ)
    (w : L) (hw : w^2 = -3) (basis : ∀ x : L, ∃ r s : ℚ, x = (r:L)+s*w) :
    ∃ bar : L ≃+* L, (∀ x, bar (bar x) = x) ∧ bar w = -w := by
  have sq : σ w ^ 2 = -3 := by rw [← map_pow,hw,map_neg,map_ofNat]
  have hc : starRingEnd ℂ (σ w) = -σ w := by
    have hh : starRingEnd ℂ (σ w) ^ 2 = σ w ^ 2 := by rw [← map_pow,sq,map_neg,map_ofNat]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with he | he
    · have e := Complex.mul_conj (σ w)
      change σ w * starRingEnd ℂ (σ w) = _ at e
      rw [he,← pow_two,sq] at e
      have h := congrArg Complex.re e
      norm_num at h
      linarith [Complex.normSq_nonneg (σ w)]
    · exact he
  have ex (x : L) : ∃ y, σ y = starRingEnd ℂ (σ x) := by
    obtain ⟨r,s,rfl⟩ := basis x
    exact ⟨(r:L)+s*(-w), by simp only [map_add,map_mul,map_ratCast,map_neg,hc]⟩
  choose f hf using ex
  have invol (x : L) : f (f x) = x := by
    apply σ.injective
    rw [hf,hf]
    simp
  let bar : L ≃+* L :=
    { toFun := f
      invFun := f
      left_inv := invol
      right_inv := invol
      map_add' := by intros; apply σ.injective; simp only [hf,map_add]
      map_mul' := by intros; apply σ.injective; simp only [hf,map_mul] }
  refine ⟨bar,invol,σ.injective ?_⟩
  change σ (f w) = _
  rw [hf,hc,map_neg]

theorem firstQuadratic {F : Type} [Field F] [NumberField F] [Algebra F ℂ]
    (w : F) (hw : w^2 = -3) :
    let L := IntermediateField.adjoin ℚ ({w} : Set F)
    ∃ (_ : NumberField L) (w₀ : L) (bar : L ≃+* L), (w₀ : F) = w ∧
      (∀ x, bar (bar x) = x) ∧ bar w₀ = -w₀ ∧ w₀^2 = -3 ∧
      ∀ x : L, ∃ r s : ℚ, x = (r:L)+s*w₀ := by
  intro L
  let w₀ : L := ⟨w,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton w)⟩
  have h : w₀^2 = -3 := by
    apply L.val.injective
    rw [map_pow,map_neg,map_ofNat]
    exact hw
  have basis (x : L) : ∃ r s : ℚ, x = (r:L)+s*w₀ := by
    obtain ⟨r,s,hs⟩ := firstQuadraticBasis w hw x x.property
    refine ⟨r,s,L.val.injective ?_⟩
    rw [map_add,map_mul,map_ratCast,map_ratCast]
    exact hs
  obtain ⟨bar,hb,hn⟩ := firstQuadraticBar ((algebraMap F ℂ).comp L.val.toRingHom) w₀ h basis
  exact ⟨NumberField.of_module_finite ℚ L,w₀,bar,rfl,hb,hn,h,basis⟩

#print axioms firstQuadratic
end Q484.Crystal.NeroFirstCopy
