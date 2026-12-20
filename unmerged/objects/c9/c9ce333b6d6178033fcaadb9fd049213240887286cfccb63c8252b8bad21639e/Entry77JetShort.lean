import Q484.Katz.Entry77Jet
import Q484.Katz.Entry77Gauge
import Q484.CrystalFull.JetShiftShortCompare

namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull PowerSeries Matrix
set_option maxHeartbeats 1600000

def entry77JetJ (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![1,0;0,-1]

private theorem jetJ_sq (R : Type*) [CommRing R] :
    entry77JetJ R * entry77JetJ R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [entry77JetJ, Matrix.mul_apply, Fin.sum_univ_two,Matrix.one_apply]

private theorem jetJ_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+ S) (M : Matrix (Fin 2) (Fin 2) R) :
    (entry77JetJ R * M * entry77JetJ R).map f =
      entry77JetJ S * M.map f * entry77JetJ S := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [entry77JetJ, Matrix.mul_apply, Fin.sum_univ_two,Matrix.vecMul,dotProduct]

private theorem jetJ_ring {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : (entry77JetJ R).map f = entry77JetJ S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [entry77JetJ]

theorem entry77GaugeA_map {R S : Type*} [CommRing R] [CommRing S]
    [CharZero R] [CharZero S] [Algebra ℚ R] [Algebra ℚ S]
    (f : R →+* S) (x : R) :
    (entry77GaugeA x).map f = entry77GaugeA (f x) := by
  have h (t : ℚ) : f (algebraMap ℚ R t) = algebraMap ℚ S t :=
    DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ R)) (algebraMap ℚ S)) t
  ext i j
  fin_cases i <;> fin_cases j <;> simp [entry77GaugeA,entry77GaugeR,h,map_ofNat]

variable {σ K : Type} [NormedField K] [Fintype σ]
    [IsUltrametricDist K] [CompleteSpace K] [CharZero K]

local instance powerSeriesCharZero : CharZero (PowerSeries K) := ⟨fun m n h => by
  simpa only [map_natCast,Nat.cast_inj] using congrArg (constantCoeff (R := K)) h⟩

theorem entry77JetLift (u c : K) (α β k : PowerSeries K)
    (L : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (conv : ∀ i j, L i j ∈ jetConvergent u) (T : Matrix (Fin 2) (Fin 2) K)
    (endpoint : jetEndpointMatrix u L conv = T)
    (init : L.map constantCoeff = 1) (flow : L.map derivative = !![α,β;-k,-α] * L)
    (gauge : let x := PowerSeries.C c + PowerSeries.X
      (2*x*(x-1)) • !![α,β;-k,-α] =
        entry77JetJ (PowerSeries K) * entry77GaugeA x * entry77JetJ (PowerSeries K)) :
    ∃ Y : Matrix (Fin 2) (Fin 2) (entry77Ring u),
      Y.map (entry77JetD u c) = entry77GaugeA (entry77X u c) * Y ∧
      Y.map (entry77Center u) = 1 ∧
      Y.map (entry77Endpoint u) = entry77JetJ K * T * entry77JetJ K := by
  let Y : Matrix (Fin 2) (Fin 2) (entry77Ring u) :=
    Matrix.of fun i j => ⟨L i j, conv i j⟩
  let J := entry77JetJ (entry77Ring u)
  refine ⟨J * Y * J,?_,?_,?_⟩
  rotate_left
  · have h : Y.map (entry77Center u) = 1 := init
    exact (jetJ_map (entry77Center u).toRingHom.toAddMonoidHom Y).trans
      (by change entry77JetJ K * Y.map (entry77Center u) * entry77JetJ K = 1
          rw [h,mul_one,jetJ_sq])
  · exact (jetJ_map (entry77Endpoint u).toRingHom.toAddMonoidHom Y).trans
      (congrArg (fun A => entry77JetJ K * A * entry77JetJ K) endpoint)
  rw [jetJ_map]
  suffices h : Y.map (entry77JetD u c) = J * entry77GaugeA (entry77X u c) * J * Y by
      rw [h]
      unfold J
      simp only [← Matrix.mul_assoc,jetJ_sq,one_mul]


  let f := (entry77Ring u).val.toRingHom
  suffices he : (Y.map (entry77JetD u c)).map f =
      (J * entry77GaugeA (entry77X u c) * J * Y).map f by
    apply Matrix.ext
    intro i j
    exact Subtype.ext (congrArg (fun M => M i j) he)
  unfold J
  rw [Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,jetJ_ring,entry77GaugeA_map]
  let x := PowerSeries.C c + PowerSeries.X
  change (2*x*(x-1)) • L.map derivative =
    entry77JetJ (PowerSeries K) * entry77GaugeA x * entry77JetJ (PowerSeries K) * L
  change (2*x*(x-1)) • !![α,β;-k,-α] = entry77JetJ (PowerSeries K) * entry77GaugeA x * entry77JetJ (PowerSeries K) at gauge
  rw [flow,← gauge,Matrix.smul_mul]

theorem entry77JetShort (P W : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (a v : σ → K) {q s : ℝ} (hq : 1 ≤ q) (hs : 0 ≤ s) (hs' : s < 1)
    (ha : ∀ i, ‖a i‖ ≤ s) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hP : ∀ i j d, ‖MvPowerSeries.coeff d (P i j)‖ ≤ max 1 (q*d.degree))
    (inv : P.map (traceTransportValue a) * W.map (traceTransportValue a) = 1)
    (u : K) (hu : ‖u‖ < 1) (d : PowerSeries K) (hd : d ∈ jetConvergent u)
    (α β k : PowerSeries K)
    (hflow : (jetShiftMatrix P a v).map derivative =
      jetShiftLongConnection d α β k * jetShiftMatrix P a v)
    (c : K) (gauge : let x := PowerSeries.C c + PowerSeries.X
      (2*x*(x-1)) • !![α,β;-k,-α] =
        entry77JetJ (PowerSeries K) * entry77GaugeA x * entry77JetJ (PowerSeries K)) :
    ∃ Y : Matrix (Fin 2) (Fin 2) (entry77Ring u),
      Y.map (entry77JetD u c) = entry77GaugeA (entry77X u c) * Y ∧
      Y.map (entry77Center u) = 1 ∧
      Y.map (entry77Endpoint u) =
        entry77JetJ K * (traceGauge (-jetAt u ⟨d,hd⟩) * P.map (traceTransportValue (a+u•v)) *
          (W.map (traceTransportValue a) * traceGauge (constantCoeff d))) * entry77JetJ K := by
  obtain ⟨conv,endpoint,init,flow⟩ :=
    jetShiftShort_side P W a v hq hs hs' ha hv hP inv u hu d hd α β k hflow
  exact entry77JetLift u c α β k _ conv _ endpoint init flow gauge

#print axioms entry77JetShort
end Q484.Katz

