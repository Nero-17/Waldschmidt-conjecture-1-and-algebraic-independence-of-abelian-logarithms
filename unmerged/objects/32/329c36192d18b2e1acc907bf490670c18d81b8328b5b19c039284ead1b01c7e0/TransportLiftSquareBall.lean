import Q484.CrystalFull.JetModelBall
import Q484.CrystalFull.JetModelComplete

namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull

theorem transport_lift_ball (K : Type*) [NormedField K] [IsUltrametricDist K]
    (p : traceTransportBall K) (n : ℕ) (hp : 0 < ‖(p : K)‖) (hlt : ‖(p : K)‖ < 1) :
    let J := (Ideal.span {p}) ^ (n+1)
    ∃ f : (traceTransportBall K ⧸ J) →+* ResidueField (traceTransportBall K),
      (∀ x, f (Ideal.Quotient.mk J x) = residue (traceTransportBall K) x) ∧
      Function.Surjective f ∧ ∀ z, f z = 0 → IsNilpotent z := by
  intro J
  have hJ : J ≤ RingHom.ker (residue (traceTransportBall K)) :=
    (Ideal.pow_le_self (Nat.succ_ne_zero n)).trans
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ((jetModelBall_residue_zero_iff p).mpr hlt)))
  refine ⟨Ideal.Quotient.lift J _ hJ, fun _ => rfl, ?_, ?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := residue_surjective y
    exact ⟨Ideal.Quotient.mk J x,rfl⟩
  · intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    intro hx
    obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (pow_pos hp (n+1))
      ((jetModelBall_residue_zero_iff x).mp hx)
    refine ⟨m, ?_⟩
    rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
    apply (jetModelComplete_mem K p hp (n+1) _).mpr
    change ‖(x : K)^m‖ ≤ _
    rw [norm_pow]
    exact hm.le
#print axioms transport_lift_ball
end Q484.Crystal

