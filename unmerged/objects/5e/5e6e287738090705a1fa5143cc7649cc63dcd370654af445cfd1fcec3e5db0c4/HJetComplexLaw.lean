import Q484.HeightFull.HJetComplexInitial
import Q484.HeightFull.ShortForm

namespace Q484.Height
open Q484.HeightGrid Q484.HeightDisk Filter Topology PowerSeries
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 300000
variable (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    {K I : Type} [NormedField K] [CharZero K] (f : K →+* ℂ)
    (F : PowerSeries K)
    (hf : ShortSeries (PowerSeries.map f F) (fun q => q^2 * Λ.weierstrassP q))
    (x y b : I → K) (g₂ : K) (hg : f g₂ = Λ.g₂)
    (z t : I → ℂ) (hs : ∀ i, S (z i) ≠ 0)
    (hx : ∀ i, f (x i) = Λ.weierstrassP (z i))
    (hy : ∀ i, f (y i) = Λ.derivWeierstrassP (z i))
    (hb : ∀ i, f (b i) = t i - ζ (z i))
include d simple zero dz hf hg hs hx hy hb

theorem initialH_chord (i j k : I) (hz : z k = z i + z j) (ht : t k = t i + t j)
    (slope : K) (hl : f slope = coverSlope Λ.weierstrassP Λ.derivWeierstrassP (z i) (z j)) :
    clearedChord f (initialH F (x i) (y i) (b i) g₂)
      (initialH F (x j) (y j) (b j) g₂) (initialH F (x k) (y k) (b k) g₂)
      (sSeries F) F (C (-2) * ySeries F) (x k) (y k) slope := by
  have h (l : I) := shortSeries_initialH Λ d simple zero dz (t l) (hs l) f F hf
    (x l) (y l) (b l) g₂ hg (hx l) (hy l) (hb l)
  have hk := h k
  have sk := hs k
  rw [hz,ht] at hk
  rw [hz] at sk
  have hu := short_actual_series d ((short_sigma_near d).mono dz) hf
  unfold clearedChord
  have hB : PowerSeries.map f (C (-2) * ySeries F) = C (-2) * ySeries (PowerSeries.map f F) := by
    rw [map_mul,map_C,map_neg,map_ofNat,series_y_map]
  rw [hx k,hy k,hz,hl,series_s_map,hB]
  exact short_chord_form (s := fun q => -2 * Λ.weierstrassP q / Λ.derivWeierstrassP q) d simple (z i) (z j) (t i) (t j) (hs i) (hs j) sk
    (h i) (h j) hk hu.2.1 hf hu.1

theorem initialH_opposite (i j : I) (hz : z j = -z i) (ht : t j = -t i) :
    clearedOpposite f (initialH F (x i) (y i) (b i) g₂)
      (initialH F (x j) (y j) (b j) g₂) (sSeries F) F (x i) := by
  have h (l : I) := shortSeries_initialH Λ d simple zero dz (t l) (hs l) f F hf
    (x l) (y l) (b l) g₂ hg (hx l) (hy l) (hb l)
  have hj := h j
  rw [hz,ht] at hj
  have hu := short_actual_series d ((short_sigma_near d).mono dz) hf
  unfold clearedOpposite
  rw [hx i,series_s_map]
  exact short_opposite_form (s := fun q => -2 * Λ.weierstrassP q / Λ.derivWeierstrassP q) d (z i) (t i) (hs i) (h i) hj hu.2.1 hf

#print axioms initialH_chord
#print axioms initialH_opposite
end Q484.Height


