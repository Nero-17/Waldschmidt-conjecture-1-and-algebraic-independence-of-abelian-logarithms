import Q484.CrystalFull.TransportActualFiber
namespace Q484.Crystal
open Q484.CrystalFull IsLocalRing
theorem transport_shift_third_coord {K R : Type} [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [CommRing R]
    (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1)
    (J : WeierstrassCurve R) (T : WeierstrassCurve (traceTransportBall K))
    (s : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1})
    (hs : ∀ k, s.val k = (traceTransportBall K).subtype (jetModelCoeffs T k) - f (jetModelCoeffs J k))
    (Y : WeierstrassCurve (traceTransportBall K))
    (hy : Y.map (residue _) = T.map (residue _)) :
    ∃ z : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1},
      Y = (jetModelUniversal J).map (traceIntegralEval f hf z.val z.property) ∧
      ∀ k, z.val k = (traceTransportBall K).subtype (jetModelCoeffs Y k) - f (jetModelCoeffs J k) := by
  apply transport_actual_fiber f hf J Y
  rw [hy]
  have hc (i : Fin 5) : residue (traceTransportBall K) (jetModelCoeffs T i) =
      residue (traceTransportBall K) (f.codRestrict (traceTransportBall K) hf (jetModelCoeffs J i)) := by
    apply (jetModelBall_residue_eq_iff _ _).mpr
    have h := s.property i
    rw [hs] at h
    exact h
  exact WeierstrassCurve.ext_iff.mpr ⟨hc 0,hc 1,hc 2,hc 3,hc 4⟩
#print axioms transport_shift_third_coord
end Q484.Crystal
