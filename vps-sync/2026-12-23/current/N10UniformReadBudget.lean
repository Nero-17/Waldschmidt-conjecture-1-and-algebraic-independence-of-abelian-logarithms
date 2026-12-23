import N10ActualSampleHeight

namespace Q484.TraceFull
open Q484.ExtensionsFull Q484.Local Q484.Smooth Q484.Criterion NumberField
open scoped NumberField Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

private theorem n10ReadCount {stage A B f l : ℕ}
    (hu : 2 ≤ (stage : ℝ)) (hs : A + B + A ≤ stage)
    (hf : f ≤ 2^(A * stage)) (hl : l ≤ 2^(B * stage)) :
    f^2 * l ≤ 2^(stage^2) ∧
    Real.logb 2 (2 + (f : ℝ)^2 * (l : ℝ)) ≤ ((stage^100 : ℕ) : ℝ) := by
  have hnat : 2 ≤ stage := by exact_mod_cast hu
  have count : f^2 * l ≤ 2^(stage^2) := by
    rw [sq, mul_right_comm]
    refine (Nat.mul_le_mul (Nat.mul_le_mul hf hl) hf).trans ?_
    rw [← pow_add, ← pow_add, ← add_mul, ← add_mul, sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right stage hs)
  have hsq : 1 ≤ stage^2 := one_le_pow₀ (by omega)
  have two : 2 ≤ (2:ℕ)^(stage^2) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hsq
  have hsize : 2 + f^2 * l ≤ 2^(stage^2 + 1) := by
    rw [pow_succ (2 : ℕ) (stage^2), mul_two ((2 : ℕ)^(stage^2))]
    exact Nat.add_le_add two count
  have exp : stage^2 + 1 ≤ stage^100 := by
    calc
      _ ≤ stage^2 + stage^2 := Nat.add_le_add_left hsq _
      _ = stage^2 * 2 := (mul_two _).symm
      _ ≤ stage^2 * stage := Nat.mul_le_mul_left _ hnat
      _ = stage^3 := (pow_succ stage 2).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hreal : 2 + (f : ℝ)^2 * (l : ℝ) ≤ (2 : ℝ)^(stage^2 + 1) := by
    exact_mod_cast hsize
  refine ⟨count,?_⟩
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hreal
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at h
  exact h.trans (Nat.cast_le.mpr exp)

private theorem n10ReadSum {P R b fieldCost prec den grid count : ℝ}
    (hp : 0 < P) (hr : 8 ≤ R)
    (hf : fieldCost ≤ P * R ^ b) (hq : prec ≤ P * R ^ b)
    (hd : den ≤ P * R ^ b) (hg : grid ≤ P * R ^ b) (hc : count ≤ P * R ^ b) :
    let total := fieldCost + prec + den + grid + count
    total ≤ P * R ^ (b + 1) ∧ total ≤ P * R ^ (max 1 (b + 2) - 1) := by
  intro total
  have pos : 0 < R := by linarith
  have first : total ≤ P * R ^ (b + 1) := by
    rw [Real.rpow_add pos, Real.rpow_one, ← mul_assoc]
    exact (show total ≤ P * R ^ b * 5 by
      unfold total
      linarith only [hf,hq,hd,hg,hc]).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have he : b + 1 ≤ max 1 (b + 2) - 1 := by linarith [le_max_right (1 : ℝ) (b + 2)]
  exact ⟨first, first.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) he) hp.le)⟩

/-- The exponent depends only on b. Neither a total sample count nor a
lower bound on the available grid budget is supplied separately. -/
theorem n10UniformReadBudget {F L : Type} [Field F] [NumberField F] [Fintype L]
    {n rows N ℓ : ℕ} (places : Finset (Ideal (𝓞 F)))
    (samples : Ideal (𝓞 F) → L → SliceArray n rows N ℓ F)
    {α β : Type} (baseDen : α → Ideal (𝓞 F)) (s : Finset α)
    (paths : ↥places → L → ReadIndex n rows N ℓ → Finset β) (len : β → ℕ)
    (factors : ↥places → L → ReadIndex n rows N ℓ → (j : β) → Fin (len j) → F)
    (m : ℕ) (d a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hneD : ∀ r ∈ s, baseDen r ≠ ⊥)
    (hd : ∀ r ∈ s, normalizedLogNorm (baseDen r) ≤ d * Real.log 2)
    (hk : ∀ v i z, ((paths v i z).card : ℝ) ≤ (2 : ℝ) ^ a)
    (hlen : ∀ v i z, ∀ j ∈ paths v i z, len j ≤ m)
    (hf : ∀ v i z, ∀ j ∈ paths v i z, ∀ k, ∃ r ∈ s, IdealClears (baseDen r) (factors v i z j k))
    (hx : ∀ v i z, ∀ j ∈ paths v i z, ∀ k, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (factors v i z j k)‖ ≤ (2 : ℝ) ^ h)
    (hsample : ∀ (v : ↥places) i r c, readMatrix (samples v.val i) (r,c) =
      ∑ j ∈ paths v i (r,c), ∏ k, factors v i (r,c) j k)
    (stage cardF cardL q : ℕ) (P R b : ℝ) (hp : 0 < P) (hr : 8 ≤ R)
    (hu : 2 ≤ (stage : ℝ)) (hstage : cardF + cardL + cardF ≤ stage)
    (hdCard : Module.finrank ℚ F ≤ 2^(cardF * stage))
    (hlCard : Fintype.card L ≤ 2^(cardL * stage))
    (hfield : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) ≤ P * R ^ b)
    (hprec : (q : ℝ) ≤ P * R ^ b)
    (hden : ((stage^100 : ℕ) : ℝ) * ((m : ℝ) * s.card * d) ≤ P * R ^ b)
    (hgrid : ((stage^100 : ℕ) : ℝ) *
      Real.logb 2 (2 + Real.sqrt (Fintype.card (ReadIndex n rows N ℓ)) *
        (2 : ℝ)^((m : ℝ) * s.card * d + (a + (m : ℝ) * h))) ≤ P * R ^ b) :
    let B := max 1 (b + 2)
    let t := stage^100
    let H := (m : ℝ) * s.card * d + (a + (m : ℝ) * h)
    0 < B ∧ Module.finrank ℚ F ^ 2 * Fintype.card L ≤ 2^(stage^2) ∧
    (t : ℝ) ≤ P * R ^ b ∧
    ∀ v ∈ places, ∀ i : L,
      let M := readMatrix (samples v i)
      let D := maximalDen M
      D ≠ ⊥ ∧ (∀ z, IdealClears D (M z)) ∧
      normalizedLogNorm D / Real.log 2 ≤ (m : ℝ) * s.card * d ∧
      ∀ σ : F →ₐ[ℚ] ℂ, (∀ z, normalizedLogNorm D / Real.log 2 +
        Real.logb 2 (max 1 ‖σ (M z)‖) ≤ H) ∧
        ‖sliceVector ((samples v i).map σ)‖ ≤
          Real.sqrt (Fintype.card (ReadIndex n rows N ℓ)) * (2 : ℝ) ^ H ∧
        let cost := Real.logb 2 (Module.finrank ℚ F : ℝ) +
          Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
          (q : ℝ) + (t : ℝ) * (normalizedLogNorm D / Real.log 2) +
          (t : ℝ) * Real.logb 2 (2 + ‖sliceVector ((samples v i).map σ)‖) +
          Real.logb 2 (2 + (Module.finrank ℚ F : ℝ)^2 * (Fintype.card L : ℝ))
        cost ≤ P * R ^ (b + 1) ∧ cost ≤ P * R ^ (B - 1) := by
  intro B t H
  let cap := Real.sqrt (Fintype.card (ReadIndex n rows N ℓ)) * (2 : ℝ) ^ H
  have hcap : 0 ≤ cap := by unfold cap; positivity
  have ht : (t : ℝ) ≤ P * R ^ b := by
    have hlog : 1 ≤ Real.logb 2 (2 + cap) := by
      have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 2) (le_add_of_nonneg_right hcap)
      rwa [Real.logb_self_eq_one (by norm_num)] at hmono
    exact (le_mul_of_one_le_right (Nat.cast_nonneg t) hlog).trans hgrid
  obtain ⟨count,small⟩ := n10ReadCount hu hstage hdCard hlCard
  refine ⟨zero_lt_one.trans_le (le_max_left _ _),count,ht,?_⟩
  intro v hv i M D
  obtain ⟨hne,clear,den,arch⟩ := n10ActualSampleHeight places samples baseDen s paths len
    factors m d a h ha hh hneD hd hk hlen hf hx hsample v hv i
  refine ⟨hne,clear,den,?_⟩
  intro σ
  obtain ⟨entry,vec⟩ := arch σ
  refine ⟨entry,vec,?_⟩
  have actual : Real.logb 2 (2 + ‖sliceVector ((samples v i).map σ)‖) ≤
      Real.logb 2 (2 + cap) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (add_le_add le_rfl vec)
  have hvec : (t : ℝ) * Real.logb 2 (2 + ‖sliceVector ((samples v i).map σ)‖) ≤
      P * R ^ b := (mul_le_mul_of_nonneg_left actual (Nat.cast_nonneg t)).trans hgrid
  have hD : (t : ℝ) * (normalizedLogNorm D / Real.log 2) ≤ P * R ^ b :=
    (mul_le_mul_of_nonneg_left den (Nat.cast_nonneg t)).trans hden
  exact n10ReadSum hp hr hfield hprec hD hvec (small.trans ht)

#print axioms n10UniformReadBudget
end Q484.TraceFull
