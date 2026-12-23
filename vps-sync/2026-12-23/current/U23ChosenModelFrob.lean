import Q484.ExtensionsFull.Choose
import Q484.ExtensionsFull.Frob
namespace Q484.ExtensionsFull
open Q484.Criterion Q484.Tensor Q484.Smooth Q484.Spectral Q484.Compression Q484.Quant
open scoped Classical

theorem u23_represented_union {F : Type} [Field F] [NumberField F]
    (S : Finset (F →ₐ[ℚ] ℂ)) (σ : F →ₐ[ℚ] ℂ) :
    represented S σ ↔ σ ∈ S ∪ S.image conjEmbedding := by
  simp only [represented, Finset.mem_union, Finset.mem_image]
  apply or_congr_right
  constructor
  · exact fun h => ⟨conjEmbedding σ,h,conjEmbedding_twice σ⟩
  · rintro ⟨τ,hτ,rfl⟩
    simpa only [conjEmbedding_twice] using hτ

private theorem u23_dim_error (d t : ℕ) (ht : 1 ≤ t)
    (P R b D W : ℝ) (hp : 0 < P) (hr : 8 ≤ R) (hb : b ≤ D) (hw : 0 ≤ W)
    (grid : (t : ℝ) * Real.logb 2 (2 + Real.sqrt d * (2 : ℝ)^W) ≤ P * R ^ b) :
    Real.sqrt d * (2 : ℝ) ^ (-(P * R ^ (D + 1))) ≤ (2 : ℝ) ^ (-(P * R ^ D)) := by
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hg : Real.sqrt d ≤ (2 : ℝ)^(P * R ^ b) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ)^W := Real.one_le_rpow (by norm_num) hw
    have h2 := le_mul_of_one_le_right (Real.sqrt_nonneg (d : ℝ)) h1
    refine h2.trans ((le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)).trans ?_)
    refine (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num)
      (by positivity : 0 < 2 + Real.sqrt d * (2 : ℝ)^W)).symm.le.trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    by_cases h : 0 ≤ Real.logb 2 (2 + Real.sqrt d * (2 : ℝ)^W)
    · exact (le_mul_of_one_le_left h ht1).trans grid
    · have hpos : 0 < R := by linarith
      exact (not_le.mp h).le.trans (by positivity)
  have hR : 1 ≤ R := by linarith
  have pos : 0 < R := by linarith
  have hbase := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR hb) hp.le
  have hh := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ R by linarith)
    (show 0 ≤ P * R ^ D by positivity)
  refine (mul_le_mul_of_nonneg_right hg (by positivity)).trans ?_
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Real.rpow_add pos, Real.rpow_one, ← mul_assoc]
  linarith only [hbase,hh]

set_option maxHeartbeats 1200000 in
theorem u23_chosen_model_frob {F L V H I : Type} [Field F] [NumberField F]
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {n m N ℓ A digits ρ t : ℕ} {B budget P R b D W : ℝ}
    (ht : 1 ≤ t) (hp : 0 < P) (hr : 8 ≤ R) (hb : b ≤ D) (hw : 0 ≤ W)
    (grid : (t : ℝ) * Real.logb 2 (2 + Real.sqrt (Fintype.card (ReadIndex n m N ℓ)) *
      (2 : ℝ)^W) ≤ P * R ^ b)
    (places : Finset V) (sample : V → L → SliceArray n m N ℓ F)
    (reps : V → L → Finset (F →ₐ[ℚ] ℂ))
    (hdis : ∀ v ∈ places, ∀ i, Disjoint (reps v i) ((reps v i).image conjEmbedding))
    (model : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i →
      RegisterModel H I n m N ℓ A digits ρ B budget ((2 : ℝ)^(-(P * R ^ (D + 1))))
        ((sample v i).map σ)) :
    ∃ Y : V → L → (F →ₐ[ℚ] ℂ) → SliceArray n m N ℓ ℂ,
      ∀ v ∈ places, ∀ i σ, σ ∈ reps v i ∪ (reps v i).image conjEmbedding →
        RegisterModel H I n m N ℓ A digits ρ B budget 0 (Y v i σ) ∧
        ‖sliceVector ((sample v i).map σ) - sliceVector (Y v i σ)‖ ≤
          (2 : ℝ)^(-(P * R ^ D)) ∧
        (∀ a c, Y v i (conjEmbedding σ) a c = star (Y v i σ a c)) ∧
        (∀ r c, stationRead (sliceRead n m N ℓ) r c (sliceVector (Y v i σ)) =
          entryRead r c (readMatrix (Y v i σ))) := by
  have sep : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i → conjEmbedding σ ∉ reps v i := by
    intro v hv i σ hs hc
    exact Finset.disjoint_left.mp (hdis v hv i) hc (Finset.mem_image_of_mem _ hs)
  obtain ⟨Y,hy,hmodel⟩ := choose_models places sample reps sep model
  refine ⟨Y, ?_⟩
  intro v hv i σ hσ
  have good := (u23_represented_union (reps v i) σ).mpr hσ
  obtain ⟨hm,he⟩ := hmodel v hv i σ good
  refine ⟨hm, ?_, hy v hv i σ good, ?_⟩
  · exact (sliceVector_error ((sample v i).map σ) (Y v i σ) (ε := (2 : ℝ)^(-(P * R ^ (D + 1)))) (by positivity) he).trans
      (u23_dim_error _ t ht P R b D W hp hr hb hw grid)
  · intro r c
    rw [stationRead_sliceRead]
    rfl

#print axioms u23_chosen_model_frob
end Q484.ExtensionsFull
