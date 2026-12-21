import JPackFlexStandardComparison
import JPackFlexPolynomial
import Q484.Crystal.TraceTransportSolution
import Q484.Crystal.TraceTransportEvaluate
namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull MvPowerSeries
variable {K L : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  [Field L] [CharZero L] [Algebra L K]
attribute [local instance] powerSeriesCharZero
set_option maxHeartbeats 3000000 in
theorem flexFrobeniusComparison (t₀ : L) (h0 : t₀ ≠ 0) (h1 : t₀ ≠ 1)
    (u : K) (hu : ‖u‖ < 1) {σ : Type} [Fintype σ]
    (q : ℕ) (hq : 1 < q)
    (M : σ → Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (F : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (V₀ : Matrix (Fin 2) (Fin 2) K)
    (prod : V₀ * F.map constantCoeff = (q : K) • (1 : Matrix (Fin 2) (Fin 2) K))
    (hrev : ∀ i j, ‖V₀ i j‖ ≤ 1) (bound : ‖(q : K)⁻¹‖ ≤ (q : ℝ))
    (integral : ∀ i j d, ‖coeff d (F i j)‖ ≤ 1)
    (hM : ∀ i, (M i).trace = 0)
    (hF : ∀ i : σ, F.map (pderiv i) =
      (((q : MvPowerSeries σ K) * X i^(q-1)) • (M i).map (expand (σ := σ) (R := K) q (by omega))) * F - F * M i)
    (a v : σ → K) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    (ha : ∀ i, ‖a i‖ ≤ s) (hv : ∀ i, ‖v i‖ ≤ 1)
    (c U V : MvPolynomial σ K)
    (sys : ∀ k, MvPolynomial.aeval (MvPowerSeries.X : σ → MvPowerSeries σ K) (U^3-27*V^2) •
      M k =
      (jetShiftNumerator c U V k).map (MvPolynomial.aeval (MvPowerSeries.X : σ → MvPowerSeries σ K)) )
    (hU : MvPolynomial.aeval (jetShiftLine a v) U =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) ((entry77LegA t₀).map (algebraMap L K)))
    (hV : MvPolynomial.aeval (jetShiftLine a v) V =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) ((entry77LegB t₀).map (algebraMap L K)))
    :

    ∃ P W : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K),
      P.map constantCoeff = 1 ∧ W.map constantCoeff = 1 ∧
      (∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 ((q : ℝ)*d.degree)) ∧
      let d := MvPolynomial.aeval (jetShiftLine a v) c
      let B := traceGauge (-PowerSeries.constantCoeff d) * P.map (traceTransportValue a) *
          (W.map (traceTransportValue (a+u•v)) * traceGauge (jetAt u ⟨d,flexPolynomialConverges u a v c⟩))
      ∃ Y : Matrix (Fin 2) (Fin 2) (entry77Ring u),
        Y.map (entry77JetD u (algebraMap L K t₀)) =
          entry77GaugeA (entry77X u (algebraMap L K t₀)) * Y ∧
        Y.map (entry77Center u) = 1 ∧
        Y.map (entry77Endpoint u) * (entry77Sign K * B * entry77Sign K) = 1 ∧
        IsUnit B.det := by
  obtain ⟨P,W,hp,hw,pw,wp,dp,_,eq,b⟩ :=
    trace_transport_solution q hq M F V₀ prod hrev bound integral hM hF
  have hP := fun i j d => (b i j d).1
  have inv := (trace_transport_evaluate q hq P W F pw wp eq integral b a s hs' ha).1
  have hend (i : σ) : ‖(a+u•v) i‖ ≤ max s ‖u‖ := by
    have hn := IsUltrametricDist.dist_triangle_max (a i+u*v i) (a i) (0 : K)
    rw [dist_zero_right,dist_zero_right,dist_eq_norm,add_sub_cancel_left,norm_mul] at hn
    exact hn.trans (max_le (le_trans (mul_le_of_le_one_right (norm_nonneg _) (hv i))
      (le_max_right _ _)) ((ha i).trans (le_max_left _ _)))
  have last := (trace_transport_evaluate q hq P W F pw wp eq integral b (a+u•v)
    (max s ‖u‖) (max_lt hs' hu) hend).1
  refine ⟨P,W,hp,hw,hP,?_⟩
  refine flexStandardComparison t₀ h0 h1 u hu P W a v
    (by exact_mod_cast hq.le : (1 : ℝ) ≤ (q : ℝ)) hs hs' ha hv hP inv last c U V ?_ hU hV
      (flexPolynomialConverges u a v c)
  intro k
  rw [dp,← smul_mul_assoc,sys]

end Q484.Katz
