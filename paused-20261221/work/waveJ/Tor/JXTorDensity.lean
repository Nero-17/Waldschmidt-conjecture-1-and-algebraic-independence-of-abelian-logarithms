import JTTorVolume
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory
open scoped ENNReal
namespace Q484.Local

theorem fwSublevel_density_bound {X : Type} [MeasurableSpace X]
    (base : Measure X) [IsFiniteMeasure base] (density : X → ℝ≥0∞)
    (S : Set X) (hs : MeasurableSet S) (C : ℝ≥0∞) (hc : C ≠ ⊤)
    (hd : ∀ᵐ x ∂base.restrict S, density x ≤ C)
    (r : ℝ) (hr : (base S).toReal ≤ r) :
    ((base.withDensity density) S).toReal ≤ C.toReal * r := by
  have h : (base.withDensity density) S ≤ C * base S := by
    rw [withDensity_apply density hs]
    calc
      _ ≤ ∫⁻ _x in S, C ∂base := lintegral_mono_ae hd
      _ = C * base S := by simp
  have hfin := ENNReal.mul_ne_top hc (measure_ne_top base S)
  calc
    _ ≤ (C * base S).toReal := ENNReal.toReal_mono hfin h
    _ = C.toReal * (base S).toReal := ENNReal.toReal_mul
    _ ≤ C.toReal * r := mul_le_mul_of_nonneg_left hr ENNReal.toReal_nonneg

theorem fwCellVolume_density_card {X Index : Type} [MeasurableSpace X]
    (base : Measure X) [IsFiniteMeasure base] (density : X → ℝ≥0∞)
    [IsFiniteMeasure (base.withDensity density)]
    (S : Set X) (hs : MeasurableSet S) (C : ℝ≥0∞) (hc : C ≠ ⊤)
    (hd : ∀ᵐ x ∂base.restrict S, density x ≤ C)
    (r : ℝ) (hr : (base S).toReal ≤ r)
    (T : Finset Index) (cell : Index → Set X)
    (hdis : Set.PairwiseDisjoint (↑T : Set Index) cell)
    (hmeas : ∀ i ∈ T, MeasurableSet (cell i))
    (m : ℕ) (hm : 0 < m)
    (hvol : ∀ i ∈ T, ((base.withDensity density) (cell i)).toReal = 1 / (m : ℝ))
    (hsub : (⋃ i ∈ T, cell i) ⊆ S) :
    (T.card : ℝ) ≤ C.toReal * r * m := by
  apply fwCellVolume_card (base.withDensity density) T cell hdis hmeas m hm hvol (C.toReal * r)
  exact le_trans (ENNReal.toReal_mono (measure_ne_top (base.withDensity density) S)
    (measure_mono hsub)) (fwSublevel_density_bound base density S hs C hc hd r hr)
end Q484.Local
