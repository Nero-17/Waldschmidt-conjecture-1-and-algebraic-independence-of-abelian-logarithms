import Q484.CrystalFull.TransportShortDiskGraph
namespace Q484.Crystal
open Filter
variable {R K : Type*} [CommRing R] [Field K] {p r : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
    {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic]
set_option maxHeartbeats 1800000

theorem transport_eventual_commute (k : TraceFrobRelated p r W W)
    (hv : ¬ IsUnit (p:R)) (ι : R →+* K)
    (X Y : Matrix (Fin 2) (Fin 2) K) (x : K)
    (n : ℕ) (a : TraceFrobRelated p (r*n) A W)
    (ha : IsUnit ((a.matrix hv).map ι))
    (hf : IsUnit ((k.matrix hv).map ι))
    (event : ∀ᶠ m : ℕ in atTop, ∀ j : TraceFrobRelated p (r*m) A W,
      let S := (j.matrix hv).map ι * traceGauge (-x)
      S * X = Y * S) :
    Commute Y ((k.matrix hv).map ι) ∧
      ∃ m : ℕ, ∃ j : TraceFrobRelated p (r*m) A W,
        let S := (j.matrix hv).map ι * traceGauge (-x)
        S * X = Y * S := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 event
  have grow (d : ℕ) : ∃ j : TraceFrobRelated p (r*(n+d)) A W, IsUnit ((j.matrix hv).map ι) := by
    induction d with
    | zero => exact ⟨a,ha⟩
    | succ d ih =>
      obtain ⟨j,hj⟩ := ih
      have l : TraceFrobRelated p (r*(n+d.succ)) A W := by
        rw [Nat.add_succ,Nat.mul_succ]
        exact j.trans k
      refine ⟨l,?_⟩
      rw [j.compose k l hv (by rw [Nat.add_succ,Nat.mul_succ]),Matrix.map_mul]
      exact hf.mul hj
  obtain ⟨j,hj⟩ := grow N
  have eq := hN (n+N) (by omega) j
  refine ⟨?_,n+N,j,eq⟩
  have l : TraceFrobRelated p (r*((n+N)+1)) A W := by
    rw [Nat.mul_succ]
    exact j.trans k
  have sq := hN ((n+N)+1) (by omega) l
  have hg : IsUnit (traceGauge (-x)) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [trace_gauge_det]; exact isUnit_one)
  apply (hj.mul hg).mul_right_cancel
  dsimp only at sq eq
  rw [j.compose k l hv (by rw [Nat.mul_succ]),Matrix.map_mul,
    mul_assoc _ _ (traceGauge _),mul_assoc _ _ X,eq] at sq
  simp only [mul_assoc] at sq ⊢
  exact sq.symm
#print axioms transport_eventual_commute
end Q484.Crystal
