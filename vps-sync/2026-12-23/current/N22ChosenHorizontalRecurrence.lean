import Q484.CrystalFull.TransportOpenDisk
import Q484.Crystal.TraceTransportExpand
import Q484.Crystal.TraceTransportPowerSystem
import Q484.Crystal.TraceTransportDet
import Q484.Crystal.TraceTransportDefectEq

namespace Q484.Crystal
open MvPowerSeries
universe u
set_option maxHeartbeats 9500000

private theorem n22_compare {σ K : Type u} [Field K] [CharZero K]
    (E Y : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (H : σ → Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (det : E.det = 1) (e0 : E.map constantCoeff = 1)
    (de : ∀ i, E.map (pderiv i) = H i * E)
    (dy : ∀ i, Y.map (pderiv i) = H i * Y) :
    Y = E * (Y.map constantCoeff).map C := by
  have l : E.adjugate * E = 1 := by rw [Matrix.adjugate_mul,det,one_smul]
  have r : E * E.adjugate = 1 := by rw [Matrix.mul_adjugate,det,one_smul]
  let U := E.adjugate * Y
  have prod : E * U = Y := by unfold U; rw [← mul_assoc,r,one_mul]
  have du (i : σ) : U.map (pderiv i) = 0 := by
    have h := trace_transport_deriv_mul (pderiv i) E U
    rw [prod,dy i,de i,mul_assoc,prod] at h
    have hz : E * U.map (pderiv i) = 0 := add_left_cancel
      (h.symm.trans (add_zero _).symm)
    have hh := congrArg (fun Z => E.adjugate * Z) hz
    simpa only [← mul_assoc,l,one_mul,mul_zero] using hh
  have u0 : U.map constantCoeff = Y.map constantCoeff := by
    have h : (E * U).map constantCoeff = E.map constantCoeff * U.map constantCoeff := by
      apply Matrix.ext
      intro i j
      simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,map_mul]
    rw [prod,e0,one_mul] at h
    exact h.symm
  have fixed : U = (Y.map constantCoeff).map C := by
    apply Matrix.ext
    intro i j
    apply MvPowerSeries.pderiv.ext
    · intro a
      have hz : pderiv a (U i j) = 0 := congrArg (fun Z => Z i j) (du a)
      rw [hz,Matrix.map_apply]
      exact ((pderiv a : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)).map_algebraMap
        ((Y.map constantCoeff) i j)).symm
    · rw [Matrix.map_apply,constantCoeff_C]
      exact congrArg (fun Z => Z i j) u0
  exact prod.symm.trans (congrArg (fun Z => E * Z) fixed)

variable {R K σ : Type u} [CommRing R] [IsDomain R] [CharZero R] [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] [Fintype σ]
    {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] [Algebra ℤ_[p] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries σ R)}) (MvPowerSeries σ R)]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]

theorem n22ChosenHorizontalRecurrence
    (A : WeierstrassCurve.Affine (MvPowerSeries σ R)) [A.IsElliptic]
    (hq : 1 < p^r) (hc : ∀ x : R, x^(p^r)-x ∈ Ideal.span {(p:R)})
    (hx : ¬ IsUnit (p:R))
    (hu : ¬ IsUnit (p:MvPowerSeries σ R)) (hv : ¬ IsUnit (p:traceTransportBall K))
    (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hp : 1 < (p:ℝ)) (hπ : ‖(p:K)‖ = 1/(p:ℝ)) :
    let h := trace_transport_power_related A r hq hc
    let F := (h.matrix hu).map (MvPowerSeries.map f)
    let q := p^r
    let M := fun i : σ => (traceCompleteConnection A hu
      ((pderiv i : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)).restrictScalars ℤ_[p])).map
        (MvPowerSeries.map f)
    ∀ P : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K),
      P.map constantCoeff = 1 → (∀ i, P.map (pderiv i) = M i * P) →
      F * P = P.map (expand (σ := σ) (R := K) q (by exact Nat.ne_of_gt (lt_trans Nat.zero_lt_one hq))) *
        (F.map constantCoeff).map C := by
  intro h F q M P h0 dP
  have nq : q ≠ 0 := by unfold q; omega
  let φ := expand (σ := σ) (R := K) q nq
  let H := fun i : σ => ((q : MvPowerSeries σ K) * X i^(q-1)) • (M i).map φ
  have sys := trace_transport_power_system A hu r hq f inj hc
  have dF (i : σ) : F.map (pderiv i) = H i * F - F * M i := sys.2 i
  have dY (i : σ) : (F * P).map (pderiv i) = H i * (F * P) := by
    rw [trace_transport_deriv_mul,dF,dP,sub_mul,mul_assoc,mul_assoc,sub_add_cancel]
  have dE (i : σ) : (P.map φ).map (pderiv i) = H i * P.map φ :=
    trace_transport_expand_mv q nq i (M i) P (dP i)
  have det : (P.map φ).det = 1 :=
    trace_transport_det_image P (trace_transport_det_mv M P dP h0 sys.1) φ.toRingHom
  have e0 : (P.map φ).map constantCoeff = 1 :=
    (trace_transport_expand_mv_zero q nq P).trans h0
  have c0 : (F * P).map constantCoeff = F.map constantCoeff * P.map constantCoeff := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,map_mul]
  have eq := n22_compare (P.map φ) (F * P) H det e0 dE dY
  rw [c0,h0,mul_one] at eq
  exact eq

#print axioms n22ChosenHorizontalRecurrence
end Q484.Crystal
