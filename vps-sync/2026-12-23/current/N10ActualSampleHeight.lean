import JPath1431Cost
import Q484.ExtensionsFull.Frob

namespace Q484.TraceFull
open Q484.ExtensionsFull Q484.Local Q484.Smooth Q484.Criterion NumberField
open scoped NumberField Classical
set_option maxHeartbeats 3000000

private theorem n10DenCostNonneg {F : Type} [Field F] [NumberField F]
    (D : Ideal (𝓞 F)) (hd : D ≠ ⊥) : 0 ≤ normalizedLogNorm D / Real.log 2 := by
  have one : 1 ≤ (Ideal.absNorm D : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hd)
  exact div_nonneg (div_nonneg (Real.log_nonneg one) (Nat.cast_nonneg _))
    (Real.log_nonneg (by norm_num))

/-- The path sum is the actual rectangular readout. Its maximal denominator
is fixed before choosing an embedding, including for the whole slice bound. -/
theorem n10ActualSampleHeight {F L : Type} [Field F] [NumberField F]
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
      ∑ j ∈ paths v i (r,c), ∏ k, factors v i (r,c) j k) :
    let H := (m : ℝ) * s.card * d + (a + (m : ℝ) * h)
    ∀ v ∈ places, ∀ i : L,
      let M := readMatrix (samples v i)
      let D := maximalDen M
      D ≠ ⊥ ∧ (∀ z, IdealClears D (M z)) ∧
      normalizedLogNorm D / Real.log 2 ≤ (m : ℝ) * s.card * d ∧
      ∀ σ : F →ₐ[ℚ] ℂ, (∀ z, normalizedLogNorm D / Real.log 2 +
        Real.logb 2 (max 1 ‖σ (M z)‖) ≤ H) ∧
        ‖sliceVector ((samples v i).map σ)‖ ≤
          Real.sqrt (Fintype.card (ReadIndex n rows N ℓ)) * (2 : ℝ) ^ H := by
  intro H v hv i M D
  let w : ↥places := ⟨v,hv⟩
  have eq : M = fun z => ∑ j ∈ paths w i z, ∏ k, factors w i z j k := by
    funext z
    exact hsample w i z.1 z.2
  have cost : maximalDen M ≠ ⊥ ∧ (∀ z, IdealClears (maximalDen M) (M z)) ∧
      normalizedLogNorm (maximalDen M) / Real.log 2 ≤ (m : ℝ) * s.card * d ∧
      ∀ (σ : F →ₐ[ℚ] ℂ) z, normalizedLogNorm (maximalDen M) / Real.log 2 +
        Real.logb 2 (max 1 ‖σ (M z)‖) ≤ H := by
    rw [eq]
    exact path1431_cost baseDen s (paths w i) len (factors w i) m d a h ha hh
      hneD hd (hk w i) (hlen w i) (hf w i) (hx w i)
  obtain ⟨hne,clear,bound,height⟩ := cost
  refine ⟨hne,clear,bound,fun σ => ⟨height σ,?_⟩⟩
  have site (z : ReadIndex n rows N ℓ) :
      sliceVector ((samples v i).map σ) z = σ (M z) := rfl
  have entry (z : ReadIndex n rows N ℓ) : ‖σ (M z)‖ ≤ (2 : ℝ) ^ H := by
    have hlog : Real.logb 2 (max 1 ‖σ (M z)‖) ≤ H :=
      (le_add_of_nonneg_left (n10DenCostNonneg D hne)).trans (height σ z)
    exact (le_max_right _ _).trans ((Real.logb_le_iff_le_rpow
      (by norm_num : (1 : ℝ) < 2) (zero_lt_one.trans_le (le_max_left _ _))).mp hlog)
  have hvec := corrected_frob_bound (sliceVector ((samples v i).map σ)) 0
    (b := (2 : ℝ) ^ H) (by positivity) (fun z => by
      change ‖sliceVector ((samples v i).map σ) z - (0 : ℂ)‖ ≤ _
      rw [sub_zero,site]
      exact entry z)
  rw [sub_zero] at hvec
  exact hvec

#print axioms n10ActualSampleHeight
end Q484.TraceFull
