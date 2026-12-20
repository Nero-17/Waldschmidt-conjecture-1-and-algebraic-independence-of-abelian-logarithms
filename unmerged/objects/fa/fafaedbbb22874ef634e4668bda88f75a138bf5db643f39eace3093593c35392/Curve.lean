import Q484.Crystal.TraceTransportPowerSystem
import Q484.GoodModel25.DetAffine
import Q484.Crystal.TraceTransportPowerModel
import Q484.Crystal.TraceTransportRelated

namespace Q484.Crystal
open MvPowerSeries
universe u
variable {R K σ : Type u} [CommRing R] [NormedField K] [CharZero K] [Fintype σ] [IsUltrametricDist K] [CompleteSpace K]
    {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries σ R)}) (MvPowerSeries σ R)]
set_option maxHeartbeats 8500000

theorem goodModel25_curve
    (A : WeierstrassCurve.Affine (MvPowerSeries σ R)) [A.IsElliptic]
    (hu : ¬ IsUnit (p:MvPowerSeries σ R)) (r : ℕ) (hq : 1 < p^r)
    (f : R →+* K) (hf : Function.Injective f)
    (hint : ∀ x, ‖f x‖ ≤ 1) (hπ : ‖(p:K)‖ = 1/(p:ℝ))
    (V : Matrix (Fin 2) (Fin 2) K) (hv : ∀ i j, ‖V i j‖ ≤ 1)
    (hc : ∀ x : R, x^(p^r)-x ∈ Ideal.span {(p:R)}) :
    let h := trace_transport_power_related A r hq hc
    let F := (h.matrix hu).map (MvPowerSeries.map f)
    let M := fun i : σ => (traceCompleteConnection A hu
      ((pderiv i : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)).restrictScalars ℤ_[p])).map
        (MvPowerSeries.map f)
    V * F.map constantCoeff = ((p^r : ℕ) : K) • (1 : Matrix (Fin 2) (Fin 2) K) →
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
  intro h F M prod
  obtain ⟨hM,hF⟩ := trace_transport_power_system A hu r hq f hf hc
  have bound : ‖((p^r : ℕ) : K)⁻¹‖ ≤ ((p^r : ℕ) : ℝ) := by
    rw [norm_inv,Nat.cast_pow,Nat.cast_pow,norm_pow,hπ,one_div,inv_pow,inv_inv]
  have integral : ∀ i j d, ‖coeff d (F i j)‖ ≤ 1 := by
    intro i j d
    unfold F
    rw [Matrix.map_apply,coeff_map]
    exact hint _
  exact goodModel25_det_affine _ hq M F V prod hv bound integral hM hF

#print axioms goodModel25_curve
end Q484.Crystal
