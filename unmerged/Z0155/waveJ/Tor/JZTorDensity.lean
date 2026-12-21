import JXTorDensity

open MeasureTheory
open scoped ENNReal
namespace Q484.Local

theorem fw_density_local_mass {X : Type*} [MeasurableSpace X]
    (base : Measure X) (density : X → ℝ≥0∞)
    (S : Set X) (hs : MeasurableSet S) (C : ℝ≥0∞)
    (hd : ∀ x ∈ S, density x ≤ C) :
    (base.withDensity density) S ≤ C * base S := by
  rw [withDensity_apply density hs]
  calc
    _ ≤ ∫⁻ _x in S, C ∂base :=
      lintegral_mono_ae ((ae_restrict_mem hs).mono hd)
    _ = C * base S := by simp

theorem fw_density_local_card {X Index : Type*} [MeasurableSpace X]
    (base : Measure X) (density : X → ℝ≥0∞)
    (S : Set X) (hs : MeasurableSet S) (hfin : base S ≠ ⊤)
    (C : ℝ≥0∞) (hc : C ≠ ⊤) (hd : ∀ x ∈ S, density x ≤ C)
    (T : Finset Index) (cell : Index → Set X)
    (hdis : Set.PairwiseDisjoint (↑T : Set Index) cell)
    (hmeas : ∀ i ∈ T, MeasurableSet (cell i))
    (m : ℕ) (hm : 0 < m)
    (hvol : ∀ i ∈ T, ((base.withDensity density) (cell i)).toReal = 1 / (m : ℝ))
    (hsub : (⋃ i ∈ T, cell i) ⊆ S) :
    (T.card : ℝ) ≤ C.toReal * (base S).toReal * m := by
  have hsum : (∑ i ∈ T, (base.withDensity density) (cell i)) ≤ C * base S := by
    rw [← measure_biUnion_finset (μ := base.withDensity density) hdis hmeas]
    exact (measure_mono hsub).trans (fw_density_local_mass base density S hs C hd)
  have hf := ENNReal.mul_ne_top hc hfin
  have hi : ∀ i ∈ T, (base.withDensity density) (cell i) ≠ ⊤ := by
    intro i h
    exact ne_top_of_le_ne_top hf ((Finset.single_le_sum
      (f := fun j => (base.withDensity density) (cell j))
      (fun _ _ => zero_le _) h).trans hsum)
  have hb := ENNReal.toReal_mono hf hsum
  rw [ENNReal.toReal_sum hi, ENNReal.toReal_mul] at hb
  apply (div_le_iff₀ (show 0 < (m : ℝ) by exact_mod_cast hm)).mp
  calc
    (T.card : ℝ) / m = ∑ _i ∈ T, 1 / (m : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ = ∑ i ∈ T, ((base.withDensity density) (cell i)).toReal :=
      Finset.sum_congr rfl fun i h => (hvol i h).symm
    _ ≤ _ := hb

end Q484.Local
