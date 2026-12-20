import Q484.HeightComplex.BadDual

namespace Q484.CrystalFull
open Q484.Height

private theorem frameDigit22 {N : ℕ} [NeZero N] (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ T : Finset (ZMod N), (T.card : ℝ) ≤ 2*r*N + 2 ∧
      ∀ (a : ZMod N) (k : ℤ), |(a.val : ℝ)/N - (x + k)| < r → a ∈ T := by
  classical
  let S := Finset.Icc ⌊(x-r)*N⌋ ⌊(x+r)*N⌋
  refine ⟨S.image (fun i : ℤ => (i : ZMod N)), ?_, ?_⟩
  · have h : ⌊(x-r)*N⌋ ≤ ⌊(x+r)*N⌋ :=
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hc : (S.card : ℤ) = ⌊(x+r)*N⌋ + 1 - ⌊(x-r)*N⌋ := by
      unfold S
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]

    have he := congrArg (fun t : ℤ => (t : ℝ)) hc
    push_cast at he
    have hi : ((S.image (fun i : ℤ => (i : ZMod N))).card : ℝ) ≤ S.card := by
      exact_mod_cast Finset.card_image_le
    exact hi.trans (by linarith [Int.floor_le ((x+r)*N), Int.lt_floor_add_one ((x-r)*N)])
  · intro a k ha
    have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    obtain ⟨h₁,h₂⟩ := abs_lt.mp ha
    refine Finset.mem_image.mpr ⟨(a.val : ℤ) - k*N, Finset.mem_Icc.mpr ⟨?_,?_⟩, by simp⟩
    · rw [← Int.floor_intCast (R := ℝ) ((a.val : ℤ) - k*N)]
      apply Int.floor_mono
      push_cast
      linarith [(lt_div_iff₀ hn).mp (show x + k - r < (a.val : ℝ)/N by linarith)]
    · apply Int.le_floor.mpr
      push_cast
      linarith [(div_lt_iff₀ hn).mp (show (a.val : ℝ)/N < x + k + r by linarith)]

set_option maxHeartbeats 1000000 in
theorem frameWindow22 {ι : Type} [Finite ι] (ω₁ ω₂ : ι → ℂ)
    (span : ∀ σ (z : ℂ), ∃ a b : ℝ, z = a * ω₁ σ + b * ω₂ σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ : ι) (N : ℕ) [NeZero N] (ε : ℝ), 0 ≤ ε →
      ∀ s p : ℂ, ∃ T : Finset (ZMod N × ZMod N),
        (T.card : ℝ) ≤ (2*C*ε*N+2)^2 ∧
        ∀ (a : ZMod N × ZMod N) (k l : ℤ),
          dist (s + ((a.1.val : ℝ)/N) • ω₁ σ + ((a.2.val : ℝ)/N) • ω₂ σ)
            (p + (k : ℝ) • ω₁ σ + (l : ℝ) • ω₂ σ) < ε → a ∈ T := by
  classical
  choose u v c hu hu' hv hv' _ cu cv using fun σ =>
    period_dual_of_span (ω₁ σ) (ω₂ σ) (span σ)
  obtain ⟨H,hH⟩ := (Set.finite_range c).bddAbove
  let C := max 1 H
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro σ N _ ε hε s p
  have hc : c σ ≤ C := (hH (Set.mem_range_self σ)).trans (le_max_right _ _)
  obtain ⟨S,hs,hs'⟩ := frameDigit22 (N:=N) (u σ p-u σ s) (mul_nonneg hC.le hε)
  obtain ⟨T,ht,ht'⟩ := frameDigit22 (N:=N) (v σ p-v σ s) (mul_nonneg hC.le hε)
  refine ⟨S ×ˢ T,?_,?_⟩
  · rw [Finset.card_product, Nat.cast_mul, sq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  intro a k l h
  rw [dist_eq_norm] at h
  have proj (f : ℂ →L[ℝ] ℝ) (hf : ‖f‖ ≤ c σ) :
      |f (s + ((a.1.val : ℝ)/N) • ω₁ σ + ((a.2.val : ℝ)/N) • ω₂ σ -
        (p + (k : ℝ) • ω₁ σ + (l : ℝ) • ω₂ σ))| < C*ε := by
    rw [← Real.norm_eq_abs]
    exact (f.le_opNorm _).trans_lt ((mul_le_mul_of_nonneg_right (hf.trans hc)
      (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left h hC))
  have h₁ := proj (u σ) (cu σ)
  have h₂ := proj (v σ) (cv σ)
  simp only [map_sub,map_add,map_smul,hu,hu',hv,hv',smul_eq_mul,mul_zero,mul_one,
    add_zero,zero_add] at h₁ h₂
  refine Finset.mem_product.mpr ⟨hs' _ k ?_,ht' _ l ?_⟩
  · convert h₁ using 2 <;> ring
  · convert h₂ using 2 <;> ring

#print axioms frameWindow22
end Q484.CrystalFull

