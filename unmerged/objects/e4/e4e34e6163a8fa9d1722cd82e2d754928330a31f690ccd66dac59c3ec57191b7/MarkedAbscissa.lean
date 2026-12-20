import Q484.HeightFull.MarkedUnitPointSlope

namespace Q484.HeightFull
open WeierstrassCurve.Affine Filter
open scoped Classical
variable {F : Type} [Field F] [CharZero F] {g₂ g₃ : F}

theorem markedX_collision (P Q : (markedShort g₂ g₃).Point)
    (hp : P ≠ 0) (hq : Q ≠ 0) (h : markedX P = markedX Q) :
    P = Q ∨ P + Q = 0 := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y a =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some u t b =>
      change x = u at h
      subst u
      have ha := (equation_iff _ _).mp a.1
      have hb := (equation_iff _ _).mp b.1
      simp only [markedShort,zero_mul,add_zero] at ha hb
      have hh : (y - t) * (y + t) = 0 := by
        linear_combination ha - hb
      rcases mul_eq_zero.mp hh with he | he
      · have := sub_eq_zero.mp he
        subst t
        exact Or.inl rfl
      · right
        apply Point.add_of_Y_eq rfl
        simpa [negY,markedShort] using eq_neg_of_add_eq_zero_left he

theorem markedX_eventually (P : (markedShort g₂ g₃).Point)
    (hp : ∀ n : ℕ, 0 < n → n • P ≠ 0) :
    ∀ᶠ n : ℕ in atTop, markedX (n • P) ≠ 0 := by
  by_cases h : ∃ m : ℕ, 0 < m ∧ markedX (m • P) = 0
  · obtain ⟨m,hm,hx⟩ := h
    filter_upwards [eventually_gt_atTop m] with n hn he
    rcases markedX_collision _ _ (hp n (by omega)) (hp m hm) (he.trans hx.symm) with e | e
    · apply hp (n-m) (by omega)
      refine add_right_cancel (show (n-m) • P + m • P = 0 + m • P from ?_)
      rw [← add_smul, Nat.sub_add_cancel (by omega), e, zero_add]
    · exact hp (n+m) (by omega) ((add_smul n m P).trans e)
  · filter_upwards [eventually_gt_atTop 0] with n hn he
    exact h ⟨n, hn, he⟩

theorem markedX_family {I H : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    [AddCommGroup H] (φ₀ : H →+ (markedShort g₂ g₃).Point)
    (P : ∀ i, J i → H) (hp : ∀ i j (n : ℕ), 0 < n → n • φ₀ (P i j) ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ i j, markedX (φ₀ (n • P i j)) ≠ 0 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  simpa only [map_nsmul] using markedX_eventually _ (hp i j)

#print axioms markedX_family
end Q484.HeightFull

