import Q484.CrystalFull.TransportPowerKillComposite
namespace Q484.Crystal
universe u
set_option maxHeartbeats 5000000
theorem transport_power_kill_finite {R : Type u} [CommRing R] {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic]
    {X Y : Matrix (Fin 2) (Fin 2) R}
    (h : TraceFrobRelated p r A W) (hu : ¬ IsUnit (p:R))
    (lifts : ∀ n : ℕ, ∀ P : TraceFrobAction (traceTransportPadicPD p (R ⧸ (Ideal.span {(p:R)})^(n+1))) (p^(n+1))
      (A.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))))
      (W.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))) (p^r),
      TransportLiftDiagram P (X.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))))
        (Y.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))))) :
    TransportFiniteGraph p r A W X Y := by
  intro n N P
  obtain ⟨Q⟩ := trace_transport_matrix_reduction A W hu r h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 n
  have eq := TraceFrobAction.matrix_map_factor (A := A) (W := W)
    (le_refl ((Ideal.span {(p:R)})^(n+1))) (trace_transport_matrix_factor_pd p _) Q P
  have e : Ideal.Quotient.factor (le_refl ((Ideal.span {(p:R)})^(n+1))) =
      RingHom.id (R ⧸ (Ideal.span {(p:R)})^(n+1)) := by
    apply RingHom.ext
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  rw [e] at eq
  have ep : Q.matrix = P.matrix := eq
  rw [← ep]
  exact (lifts n Q).square
#print axioms transport_power_kill_finite
end Q484.Crystal
