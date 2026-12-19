import Q484.CrystalFull.JetShiftMatrix
import Q484.CrystalFull.JetShiftGauge
import Q484.CrystalFull.JetShiftDet

namespace Q484.CrystalFull
open MvPowerSeries Q484.Crystal
variable {σ K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [Fintype σ]

theorem jetShiftSolution (q : ℕ) (hq : 1 < q)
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
    (A B : Matrix (Fin 2) (Fin 2) (PowerSeries K)) {D : ℝ}
    (hA : ∀ i j n, ‖PowerSeries.coeff n (A i j)‖ ≤ D)
    (hB : ∀ i j n, ‖PowerSeries.coeff n (B i j)‖ ≤ D) :
    let L := A * jetShiftMatrix P a b * B
    (∀ i j (n : ℕ), 0 < n → ‖PowerSeries.coeff n (L i j)‖ ≤
      2*D*((q:ℝ)/(1-r)^2)*D*n) ∧
    ∀ u : K, ‖u‖ < 1 → ∀ i j, L i j ∈ jetConvergent u := by
  intro L
  have h := fun i j n => (jetShiftMatrix_frob q hq φ hφ P F V prod hv bound hF hP h0 eq
    a b hr hr' ha hb i j n).1
  refine ⟨jetShiftGauge_pos A _ B hA h hB,?_⟩
  intro u hu i j
  exact jetShiftConvergent u hu _ (jetShiftGauge_bound A _ B hA h hB i j)

end Q484.CrystalFull
