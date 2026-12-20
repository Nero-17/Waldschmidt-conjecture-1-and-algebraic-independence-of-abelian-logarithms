import Q484.Crystal.TraceTransportRelated
namespace Q484.Crystal
variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
    {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic]
set_option maxHeartbeats 2000000

theorem transport_frob_reference_powers (hv : ¬ IsUnit (p:R))
    (a : TraceFrobRelated p 1 A A) (b : TraceFrobRelated p 0 A W)
    (c : TraceFrobRelated p 0 W A) (n : ℕ) (w : TraceFrobRelated p n W W) :
    c.matrix hv * w.matrix hv * b.matrix hv = (a.matrix hv)^n := by
  have iter (m : ℕ) : ∃ h : TraceFrobRelated p m A A, h.matrix hv = (a.matrix hv)^m := by
    induction m with
    | zero =>
      have h : TraceFrobRelated p 0 A A := b.trans c
      exact ⟨h,by rw [h.identity hv rfl,pow_zero]⟩
    | succ m ih =>
      obtain ⟨h,hm⟩ := ih
      exact ⟨h.trans a,by rw [h.compose a (h.trans a) hv rfl,hm,pow_succ']⟩
  obtain ⟨h,hm⟩ := iter n
  rw [mul_assoc,← b.compose w (b.trans w) hv rfl,← (b.trans w).compose c h hv (by omega),hm]

#print axioms transport_frob_reference_powers
end Q484.Crystal
