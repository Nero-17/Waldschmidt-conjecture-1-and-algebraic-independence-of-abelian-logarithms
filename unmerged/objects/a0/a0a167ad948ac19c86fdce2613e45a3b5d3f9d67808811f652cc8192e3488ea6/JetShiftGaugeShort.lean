import Q484.CrystalFull.JetShiftGauge
import Q484.CrystalFull.JetLongSeries
import Q484.Crystal.TraceTransportGauge

namespace Q484.CrystalFull
open PowerSeries Q484.Crystal
variable {R K : Type*} [CommRing R] [NormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
theorem jetShiftGauge_const (B : Matrix (Fin 2) (Fin 2) K) {D : ℝ}
    (hB : ∀ i j, ‖B i j‖ ≤ D) (i j : Fin 2) (n : ℕ) :
    ‖coeff n ((B.map PowerSeries.C) i j)‖ ≤ D := by
  change ‖coeff n (PowerSeries.C (B i j))‖ ≤ D
  rw [coeff_C]
  split
  · exact hB i j
  · rw [norm_zero]
    exact (norm_nonneg _).trans (hB i j)

omit [IsUltrametricDist K] in
theorem jetShiftGauge_shear (s : PowerSeries K) {D : ℝ} (hd : 1 ≤ D)
    (hs : ∀ n, ‖coeff n s‖ ≤ D) (i j : Fin 2) (n : ℕ) :
    ‖coeff n (traceGauge s i j)‖ ≤ D := by
  have hz := zero_le_one.trans hd
  have one : ‖coeff n (1 : PowerSeries K)‖ ≤ D := by
    rw [coeff_one]
    split <;> simp [hd,hz]
  fin_cases i <;> fin_cases j
  · exact one
  · change ‖coeff n (0 : PowerSeries K)‖ ≤ D
    simpa using hz
  · exact hs n
  · exact one

variable [CharZero K]

theorem jetShiftGauge_long (ι : R →+* K) (hι : ∀ a, ‖ι a‖ ≤ 1)
    (b₂ : PowerSeries R) (i j : Fin 2) (n : ℕ) :
    ‖coeff n (traceGauge (-(jetLongSeries ι b₂)) i j)‖ ≤ ‖(12:K)⁻¹‖ := by
  have hd : 1 ≤ ‖(12:K)⁻¹‖ := by
    have h := (trace_transport_gauge (0:K) 0 (by simp) (by simp)).1 0 0
    change ‖(1:K)‖ ≤ _ at h
    rwa [norm_one] at h
  apply jetShiftGauge_shear _ hd _ i j n
  intro m
  rw [map_neg,norm_neg,jetLongSeries,coeff_mul_C,coeff_map,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hι _)

theorem jetShiftGauge_short (ι : R →+* K) (hι : ∀ a, ‖ι a‖ ≤ 1)
    (b₂ : PowerSeries R) (L : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (B : Matrix (Fin 2) (Fin 2) K) {q D : ℝ} (hd : ‖(12:K)⁻¹‖ ≤ D)
    (hL : ∀ i j n, ‖coeff n (L i j)‖ ≤ q*((n:ℝ)+1))
    (hB : ∀ i j, ‖B i j‖ ≤ D) (i j : Fin 2) (n : ℕ) (hn : 0 < n) :
    ‖coeff n ((traceGauge (-(jetLongSeries ι b₂)) * L * B.map PowerSeries.C) i j)‖ ≤
      2*D*q*D*(n:ℝ) :=
  jetShiftGauge_pos _ L _ (fun a b m => (jetShiftGauge_long ι hι b₂ a b m).trans hd)
    hL (jetShiftGauge_const B hB) i j n hn

end Q484.CrystalFull
