import Q484.MixedSlots.ThreeShiftLongOutsideN7

namespace Q484.MixedSlots
open Q484.Height Q484.Crystal WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 1800000

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] [DecidableEq K]

theorem threeShiftLongDenN7 (W : WeierstrassCurve.Affine K)
    (h₁ : ‖W.a₁‖ ≤ 1) (h₂ : ‖W.a₂‖ ≤ 1) (h₃ : ‖W.a₃‖ ≤ 1)
    (h₄ : ‖W.a₄‖ ≤ 1) (h₆ : ‖W.a₆‖ ≤ 1)
    (N : ℕ) (hn : 0 < ‖(N:K)‖) (P : W.Point) :
    ∃ t : ℝ, 0 ≤ t ∧ t < ‖(N:K)‖ ∧ ∀ r : ℝ, t ≤ r →
      ¬ threeShiftLongDiskN7 W r P →
      P ≠ 0 ∧ ‖(N:K)^2 * affineCoords W P false‖ ≤ 1 ∧
        ‖(N:K)^3 * affineCoords W P true‖ ≤ 1 := by
  by_cases hout : ¬ threeShiftLongDiskN7 W ‖(N:K)‖ P
  · obtain ⟨hp,hx,hy⟩ := threeShiftLongOutsideN7 W h₁ h₂ h₃ h₄ h₆ hn
      (IsUltrametricDist.norm_natCast_le_one K N) P hout
    refine ⟨0,le_rfl,hn,fun _ _ _ => ⟨hp,?_,?_⟩⟩
    · rw [norm_mul,norm_pow,mul_comm]
      exact (le_div_iff₀ (pow_pos hn 2)).mp hx
    · rw [norm_mul,norm_pow,mul_comm]
      exact (le_div_iff₀ (pow_pos hn 3)).mp hy
  by_cases hzero : P = 0
  · exact ⟨0,le_rfl,hn,fun _ _ h => (h (Or.inl hzero)).elim⟩
  cases P with
  | zero => exact (hzero rfl).elim
  | some x y h =>
    by_cases hx : 1 < ‖x‖
    · obtain ⟨hy,ht,_,hw,hz⟩ := long_ball_norm W h₁ h₂ h₃ h₄ h₆ x y h.1 hx
      by_cases hlt : ‖x/y‖ < ‖(N:K)‖
      · refine ⟨_,ht.le,hlt,fun r hr ho => ?_⟩
        exact (ho (Or.inr ⟨hy,hw.le.trans (pow_le_pow_left₀ ht.le hr 3),hr⟩)).elim
      refine ⟨0,le_rfl,hn,fun _ _ _ => ⟨hzero,?_,?_⟩⟩
      · change ‖(N:K)^2 * x‖ ≤ 1
        rw [norm_mul,norm_pow,mul_comm]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le (le_of_not_gt hlt) 2)
          (norm_nonneg x)).trans hz.le
      · change ‖(N:K)^3 * y‖ ≤ 1
        have he := (pow_le_pow_left₀ hn.le (le_of_not_gt hlt) 3).trans hw.ge
        rw [norm_div,norm_one,le_div_iff₀ (norm_pos_iff.mpr hy)] at he
        rw [norm_mul,norm_pow]
        exact he
    have hy : ‖y‖ ≤ 1 := le_of_not_gt fun e =>
      hx (threeShiftLongLargeXN7 W h₁ h₂ h₃ h₄ h₆ x y h.1 e)
    have hN := IsUltrametricDist.norm_natCast_le_one K N
    refine ⟨0,le_rfl,hn,fun _ _ _ => ⟨hzero,?_,?_⟩⟩
    · change ‖(N:K)^2 * x‖ ≤ 1
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hn.le hN)).trans (le_of_not_gt hx)
    · change ‖(N:K)^3 * y‖ ≤ 1
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hn.le hN)).trans hy

theorem threeShiftLongGridDenN7 {L G : Type} [Fintype L] [Fintype G]
    (D : L → WeierstrassCurve.Affine K)
    (integral : ∀ l, ‖(D l).a₁‖ ≤ 1 ∧ ‖(D l).a₂‖ ≤ 1 ∧ ‖(D l).a₃‖ ≤ 1 ∧
      ‖(D l).a₄‖ ≤ 1 ∧ ‖(D l).a₆‖ ≤ 1)
    (N : ℕ) (hn : 0 < ‖(N:K)‖) (P : ∀ l, G → (D l).Point) :
    ∃ r : ℝ, ‖(N:K)‖/2 ≤ r ∧ r < ‖(N:K)‖ ∧
      ∀ l g, ¬ threeShiftLongDiskN7 (D l) r (P l g) →
        P l g ≠ 0 ∧ ‖(N:K)^2 * affineCoords (D l) (P l g) false‖ ≤ 1 ∧
          ‖(N:K)^3 * affineCoords (D l) (P l g) true‖ ≤ 1 := by
  have h := fun (i : L × G) => threeShiftLongDenN7 (D i.1) (integral i.1).1
    (integral i.1).2.1 (integral i.1).2.2.1 (integral i.1).2.2.2.1
    (integral i.1).2.2.2.2 N hn (P i.1 i.2)
  choose t ht using h
  let S := insert (‖(N:K)‖/2) (Finset.univ.image t)
  have hs : ‖(N:K)‖/2 ∈ S := Finset.mem_insert_self _ _
  have ne : S.Nonempty := ⟨_,hs⟩
  refine ⟨S.max' ne,Finset.le_max' _ _ hs,?_,fun l g => (ht (l,g)).2.2 _ ?_⟩
  · have mem := S.max'_mem ne
    rcases Finset.mem_insert.mp mem with e | e
    · rw [e]; linarith
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp e
    rw [← hi]
    exact (ht i).2.1
  · exact Finset.le_max' S _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(l,g),Finset.mem_univ _,rfl⟩))

#print axioms threeShiftLongGridDenN7
end Q484.MixedSlots
