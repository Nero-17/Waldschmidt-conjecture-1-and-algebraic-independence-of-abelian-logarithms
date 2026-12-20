import Q484.Crystal.TraceTransportRelated

namespace Q484.Crystal
variable {R K : Type*} [CommRing R] [Field K] {p r : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
    {A B W : WeierstrassCurve.Affine R} [A.IsElliptic] [B.IsElliptic] [W.IsElliptic]
    (k : TraceFrobRelated p r W W) (hv : ¬ IsUnit (p:R)) (f : R →+* K)
    (U : Matrix (Fin 2) (Fin 2) K) (inv : U * (k.matrix hv).map f = 1)
set_option maxHeartbeats 1800000
include inv

theorem transport_stable_add (n m : ℕ) (l : TraceFrobRelated p (r*n) A W) :
    ∃ j : TraceFrobRelated p (r*(n+m)) A W,
      U^(n+m) * (j.matrix hv).map f = U^n * (l.matrix hv).map f := by
  induction m with
  | zero => exact ⟨l,rfl⟩
  | succ m ih =>
    obtain ⟨j,hj⟩ := ih
    have rel : TraceFrobRelated p (r*(n+m.succ)) A W := by
      rw [Nat.add_succ,Nat.mul_succ]
      exact j.trans k
    refine ⟨rel,?_⟩
    rw [j.compose k rel hv (by rw [Nat.add_succ,Nat.mul_succ]), Matrix.map_mul,
      Nat.add_succ,pow_succ,mul_assoc,← mul_assoc U,inv,one_mul,hj]

theorem transport_stable_eq (n m : ℕ) (l : TraceFrobRelated p (r*n) A W)
    (j : TraceFrobRelated p (r*m) A W) :
    U^n * (l.matrix hv).map f = U^m * (j.matrix hv).map f := by
  obtain ⟨a,ha⟩ := transport_stable_add k hv f U inv n m l
  obtain ⟨b,hb⟩ := transport_stable_add k hv f U inv m n j
  revert hb b
  rw [Nat.add_comm m n]
  intro b hb
  exact ha.symm.trans hb

theorem transport_stable_natural (n m : ℕ) (l : TraceFrobRelated p (r*n) A W)
    (j : TraceFrobRelated p (r*m) B W) (a : TraceFrobRelated p 0 A B) :
    U^n * (l.matrix hv).map f = U^m * (j.matrix hv).map f * (a.matrix hv).map f := by
  have b : TraceFrobRelated p (r*m) A W := by simpa only [zero_add] using a.trans j
  rw [transport_stable_eq k hv f U inv n m l b,
    a.compose j b hv (zero_add _).symm,Matrix.map_mul,mul_assoc]

end Q484.Crystal

