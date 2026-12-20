import Q484.GoodModel25.Inverse
import Q484.Crystal.TraceTransportDetValue
import Q484.Crystal.TraceTransportDet

namespace Q484.Crystal
open MvPowerSeries
set_option maxHeartbeats 2500000

theorem goodModel25_det_affine {σ K : Type*} [Fintype σ]
    [NormedField K] [CompleteSpace K] [CharZero K] [IsUltrametricDist K]
    (q : ℕ) (hq : 1 < q)
    (M : σ → Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (F : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (V : Matrix (Fin 2) (Fin 2) K)
    (prod : V * F.map constantCoeff = (q : K) • (1 : Matrix (Fin 2) (Fin 2) K))
    (hv : ∀ i j, ‖V i j‖ ≤ 1) (bound : ‖(q : K)⁻¹‖ ≤ (q : ℝ))
    (integral : ∀ i j d, ‖coeff d (F i j)‖ ≤ 1)
    (hM : ∀ i, (M i).trace = 0)
    (hF : ∀ i : σ, F.map (pderiv i) =
      (((q : MvPowerSeries σ K) * X i^(q-1)) •
        (M i).map (expand (σ := σ) (R := K) q (by omega))) * F - F * M i) :
    ∃ P R : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K),
      P.map constantCoeff = 1 ∧ R.map constantCoeff = 1 ∧
      (∀ i, P.map (pderiv i) = M i * P) ∧ (∀ i, R.map (pderiv i) = -(R * M i)) ∧
      ∀ (a s : σ → K) (r : ℝ), r < 1 → (∀ i, ‖a i‖ ≤ r) → (∀ i, ‖s i‖ ≤ 1) →
      ∀ u : K, ‖u‖ < 1 →
        let t := fun i => a i + u * s i
        let ev := fun f : MvPowerSeries σ K => ∑' d, traceTransportTerm t f d
        (∀ i j, Summable (traceTransportTerm t (P i j))) ∧
        (∀ i j, Summable (traceTransportTerm t (R i j))) ∧
        P.map ev * R.map ev = 1 ∧ R.map ev * P.map ev = 1 ∧
        (P.map ev).det = 1 ∧ (R.map ev).det = 1 ∧
        (P.map (fun f => ∑' d, traceTransportTerm a f d) * R.map ev).det = 1 ∧
        (P.map ev * R.map (fun f => ∑' d, traceTransportTerm a f d)).det = 1 := by
  obtain ⟨P,R,p0,r0,dp,dr,he⟩ :=
    goodModel25_inverse_affine q hq M F V prod hv bound integral hM hF
  have hd := trace_transport_det_mv M P dp p0 hM
  have both (t : σ → K) (hp : ∀ i j, Summable (traceTransportTerm t (P i j)))
      (hpr : P.map (fun f => ∑' d, traceTransportTerm t f d) *
        R.map (fun f => ∑' d, traceTransportTerm t f d) = 1) :
      (P.map (fun f => ∑' d, traceTransportTerm t f d)).det = 1 ∧
      (R.map (fun f => ∑' d, traceTransportTerm t f d)).det = 1 := by
    have h := trace_transport_det_value P t hp hd
    have h' := congrArg Matrix.det hpr
    rw [Matrix.det_mul,h,one_mul,Matrix.det_one] at h'
    exact ⟨h,h'⟩
  refine ⟨P,R,p0,r0,dp,dr,?_⟩
  intro a s r hr ha hs u hu
  obtain ⟨hp,hR,pr,rp⟩ := he a s r hr ha hs u hu
  obtain ⟨hp0,_,pr0,_⟩ := he a s r hr ha hs 0 (by simp)
  obtain ⟨dP,dR⟩ := both (fun i => a i + u * s i) hp pr
  have h0 := both (fun i => a i + 0 * s i) hp0 pr0
  simp only [zero_mul,add_zero] at h0
  refine ⟨hp,hR,pr,rp,dP,dR,?_,?_⟩
  · rw [Matrix.det_mul,h0.1,dR,one_mul]
  · rw [Matrix.det_mul,dP,h0.2,one_mul]

end Q484.Crystal
