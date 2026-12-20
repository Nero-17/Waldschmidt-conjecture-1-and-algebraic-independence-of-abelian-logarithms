import Q484.CrystalFull.JetShiftGaugeEndpoint
import Q484.Crystal.TraceTransportPower

namespace Q484.CrystalFull
open PowerSeries Q484.Crystal
variable {σ R K : Type*} [CommRing R] [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Fintype σ] [CharZero K]

theorem jetShiftGauge_right (ι : R →+* K) (hι : ∀ a, ‖ι a‖ ≤ 1)
    (b₂ : PowerSeries R) (B : Matrix (Fin 2) (Fin 2) K) {M : ℝ}
    (hB : ∀ i j, ‖B i j‖ ≤ M) (i j : Fin 2) :
    ‖(B * traceGauge (constantCoeff (jetLongSeries ι b₂))) i j‖ ≤ M*‖(12:K)⁻¹‖ := by
  apply trace_transport_matrix_mul_bound _ _ M _ ((norm_nonneg _).trans (hB i j))
    (norm_nonneg _) hB _ i j
  intro a b
  have h := jetShiftGauge_long ι hι b₂ a b 0
  rw [coeff_zero_eq_constantCoeff] at h
  fin_cases a <;> fin_cases b <;> simpa [traceGauge] using h

theorem jetShiftGauge_normalized (ι : R →+* K) (hι : ∀ a, ‖ι a‖ ≤ 1)
    (b₂ : PowerSeries R) (P B : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (a b : σ → K) {q r : ℝ} (hq : 1 ≤ q) (hr : 0 ≤ r) (hr' : r < 1)
    (ha : ∀ i, ‖a i‖ ≤ r) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hP : ∀ i j d, ‖MvPowerSeries.coeff d (P i j)‖ ≤ max 1 (q * d.degree))
    (hB : ∀ i j d, ‖MvPowerSeries.coeff d (B i j)‖ ≤ max 1 (q * d.degree))
    (inv : P.map (traceTransportValue a) * B.map (traceTransportValue a) = 1) :
    let D := max ‖(12:K)⁻¹‖ (q/(1-r)^2*‖(12:K)⁻¹‖)
    let s := jetLongSeries ι b₂
    let L := traceGauge (-s) * jetShiftMatrix P a b *
      (B.map (traceTransportValue a) * traceGauge (constantCoeff s)).map PowerSeries.C
    L.map constantCoeff = 1 ∧
    (∀ i j n, ‖coeff n (L i j)‖ ≤ D*(q/(1-r)^2)*D*((n:ℝ)+1)) ∧
    (∀ i j (n : ℕ), 0 < n → ‖coeff n (L i j)‖ ≤ 2*D*(q/(1-r)^2)*D*n) := by
  intro D s L
  have left (i j : Fin 2) (n : ℕ) : ‖coeff n (traceGauge (-s) i j)‖ ≤ D :=
    (jetShiftGauge_long ι hι b₂ i j n).trans (le_max_left _ _)
  have right := jetShiftGauge_const _ (fun i j =>
    (jetShiftGauge_right ι hι b₂ _ (jetShiftGauge_start B a hq hr hr' ha hB) i j).trans
      (show _ ≤ D from le_max_right _ _))
  have mid := fun i j n => (jetShiftMatrix_bound P a b hq hr hr' ha hb hP i j n).2
  refine ⟨jetShiftGauge_initial s _ _ ?_,jetShiftGauge_bound _ _ _ left mid right,
    jetShiftGauge_pos _ _ _ left mid right⟩
  have he : (jetShiftMatrix P a b).map constantCoeff = P.map (traceTransportValue a) := by
    ext i j
    apply jetShiftSeries_constantCoeff (P i j) a b (q := q) hr hr' ha
    intro d
    have hn := zero_le_one.trans hq
    rw [mul_add,mul_one]
    exact (hP i j d).trans (max_le (hq.trans (le_add_of_nonneg_left (by positivity)))
      (le_add_of_nonneg_right hn))
  rw [he,inv]

end Q484.CrystalFull
