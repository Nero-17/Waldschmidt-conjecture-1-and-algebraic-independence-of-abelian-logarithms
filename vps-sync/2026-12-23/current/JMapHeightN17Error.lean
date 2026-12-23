import Q484.HeightGrid.SeriesBudget
namespace Q484.HeightGrid
open Q484.Crystal
open Q484.Division
open Q484.Local Q484.Tensor Q484.Main Q484.Stopping Real
open scoped Classical NumberField
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral


theorem n17Error {I J F K T Row : Type} [Field F] [NormedField K]
    [CompleteSpace K] (S : Row → MarkSeries I J F T) (keep : Row → Prop) (c : I → F)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (σ : F →+* K) (x : MarkParam I J → K)
    {gain m P : ℝ} (hg : 0 < gain) (hp : 0 ≤ P) (hm : m ≤ P)
    (R : MarkParam I J → ℝ) (pos : ∀ j, 0 ≤ R j)
    (hx : ∀ j, ‖x (.inl j)‖ ≤ R (.inl j) * (2 : ℝ)^(-gain))
    (hc : ∀ i, ‖σ (c i)‖ ≤ R (.inr i) * (2 : ℝ)^(-gain))
    (hj : ∀ r, keep r → ∀ n, ∀ b ∈ (S r).terms n, ‖eval x (MvPolynomial.map σ ((S r).jet n b))‖ *
      ∏ j, R ((S r).index n b j) ≤ (2 : ℝ)^m) :
    ∀ r, ‖(if keep r then eval x (MvPolynomial.map σ
      (jetCut ((S r).layer c) (seriesCutOrder gain P))) else 0) -
      (if keep r then ∑' n, eval x (MvPolynomial.map σ ((S r).layer c n)) else 0)‖ ≤
      (2 : ℝ)^(-40 * P) := by
  intro r
  by_cases h : keep r
  · rw [if_pos h, if_pos h, norm_sub_rev]
    exact MarkSeries.uniform_error (S r) c ultra σ x hg hp hm R pos hx hc (hj r h)
  · rw [if_neg h, if_neg h, sub_self, norm_zero]
    positivity
end Q484.HeightGrid
