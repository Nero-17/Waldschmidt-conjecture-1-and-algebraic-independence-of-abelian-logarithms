import Q484.Crystal.TraceTransportBounds
import Q484.CrystalFull.JetShiftAll

namespace Q484.CrystalFull
open MvPowerSeries Q484.Crystal
variable {σ K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [Fintype σ]

noncomputable def jetShiftMatrix (P : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (a b : σ → K) := P.map (fun f => jetShiftSeries f a b)

theorem jetShiftMatrix_bound (P : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (a b : σ → K) {q r : ℝ} (hq : 1 ≤ q) (hr : 0 ≤ r) (hr' : r < 1)
    (ha : ∀ i, ‖a i‖ ≤ r) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hP : ∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 (q * d.degree)) (i j : Fin 2) (n : ℕ) :
    HasSum (fun D : ℕ => jetShiftLayer (P i j) a b D n)
      (PowerSeries.coeff n (jetShiftMatrix P a b i j)) ∧
    ‖PowerSeries.coeff n (jetShiftMatrix P a b i j)‖ ≤ q/(1-r)^2 * ((n:ℝ)+1) := by
  have hp (d : σ →₀ ℕ) : ‖coeff d (P i j)‖ ≤ q*((d.degree:ℝ)+1) := by
    have hn := mul_nonneg (by linarith : 0 ≤ q) (Nat.cast_nonneg (α:=ℝ) d.degree)
    exact (hP i j d).trans (max_le (by linarith) (by linarith))
  exact ⟨jetShiftSeries_all _ _ _ hr hr' ha hb hp n,
    (jetShiftSeries_bound _ _ _ hr hr' ha hb hp n).2⟩

theorem jetShiftMatrix_frob (q : ℕ) (hq : 1 < q)
    (φ : MvPowerSeries σ K →+* MvPowerSeries σ K)
    (hφ : ∀ f d, coeff d (φ f) = 0 ∨ ∃ a, q • a = d ∧ coeff d (φ f) = coeff a f)
    (P F : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (V : Matrix (Fin 2) (Fin 2) K)
    (prod : V * F.map constantCoeff = (q : K) • (1 : Matrix (Fin 2) (Fin 2) K))
    (hv : ∀ i j, ‖V i j‖ ≤ 1) (bound : ‖(q : K)⁻¹‖ ≤ (q : ℝ))
    (hF : ∀ i j d, ‖coeff d (F i j)‖ ≤ 1)
    (hP : P.det = 1) (h0 : P.map constantCoeff = 1)
    (eq : F * P = P.map φ * (F.map constantCoeff).map C)
    (a b : σ → K) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (ha : ∀ i, ‖a i‖ ≤ r) (hb : ∀ i, ‖b i‖ ≤ 1)
    (i j : Fin 2) (n : ℕ) :
    ‖PowerSeries.coeff n (jetShiftMatrix P a b i j)‖ ≤ (q:ℝ)/(1-r)^2 * ((n:ℝ)+1) ∧
    ‖PowerSeries.coeff n (jetShiftMatrix P.adjugate a b i j)‖ ≤ (q:ℝ)/(1-r)^2 * ((n:ℝ)+1) := by
  have h := trace_transport_bounds q hq φ hφ P F V prod hv bound hF hP h0 eq
  have q1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq.le
  exact ⟨(jetShiftMatrix_bound P a b q1 hr hr' ha hb (fun i j d => (h d i j).1) i j n).2,
    (jetShiftMatrix_bound P.adjugate a b q1 hr hr' ha hb (fun i j d => (h d i j).2) i j n).2⟩

end Q484.CrystalFull
