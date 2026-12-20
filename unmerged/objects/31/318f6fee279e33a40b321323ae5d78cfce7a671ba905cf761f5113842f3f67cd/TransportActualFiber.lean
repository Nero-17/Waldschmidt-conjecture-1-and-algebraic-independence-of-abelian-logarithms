import Q484.CrystalFull.JetModelFiber
import Q484.CrystalFull.JetModelBall
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {R K O : Type*} [CommRing R] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CommRing O] [IsLocalRing O]
set_option maxHeartbeats 2200000

theorem transport_actual_fiber (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1)
    (L : WeierstrassCurve R) (D : WeierstrassCurve (traceTransportBall K))
    (eq : D.map (residue _) =
      L.map ((residue (traceTransportBall K)).comp (f.codRestrict (traceTransportBall K) hf))) :
    ∃ s : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1},
      D = (jetModelUniversal L).map (traceIntegralEval f hf s.val s.property) ∧
      ∀ i, s.val i = (traceTransportBall K).subtype (jetModelCoeffs D i) - f (jetModelCoeffs L i) := by
  let s := fun i => (traceTransportBall K).subtype (jetModelCoeffs D i) - f (jetModelCoeffs L i)
  have hs (i : Fin 5) : ‖s i‖ < 1 := by
    apply (jetModelBall_residue_eq_iff (jetModelCoeffs D i)
      (f.codRestrict (traceTransportBall K) hf (jetModelCoeffs L i))).mp
    have h := congrArg (fun W => jetModelCoeffs W i) eq
    fin_cases i <;> exact h
  refine ⟨⟨s,hs⟩,?_,fun _ => rfl⟩
  have hc (i : Fin 5) : jetModelCoeffs D i =
      traceIntegralEval f hf s hs (MvPowerSeries.C (jetModelCoeffs L i) + MvPowerSeries.X i) := by
    apply Subtype.ext
    change (traceTransportBall K).subtype (jetModelCoeffs D i) = (traceTransportBall K).subtype (traceIntegralEval f hf s hs (MvPowerSeries.C (jetModelCoeffs L i) + MvPowerSeries.X i))
    rw [jetModelFiber_coord]
    simp [s]
  ext1
  · exact hc 0
  · exact hc 1
  · exact hc 2
  · exact hc 3
  · exact hc 4

theorem transport_actual_changed_fiber (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1)
    (L : WeierstrassCurve R) (α : O →+* traceTransportBall K) [IsLocalHom α]
    (D : WeierstrassCurve O) (v : VariableChange O) (Y : WeierstrassCurve (ResidueField O))
    (h : v.map (residue O) • D.map (residue O) = Y)
    (hy : Y.map (ResidueField.map α) =
      L.map ((residue (traceTransportBall K)).comp (f.codRestrict (traceTransportBall K) hf))) :
    ∃ s : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1},
      (v • D).map α = (jetModelUniversal L).map (traceIntegralEval f hf s.val s.property) ∧
      ∀ i, s.val i = (traceTransportBall K).subtype (jetModelCoeffs ((v • D).map α) i) - f (jetModelCoeffs L i) := by
  apply transport_actual_fiber
  have he : (residue (traceTransportBall K)).comp α = (ResidueField.map α).comp (residue O) :=
    RingHom.ext fun x => (ResidueField.map_residue α x).symm
  rw [WeierstrassCurve.map_map,he,← WeierstrassCurve.map_map,← WeierstrassCurve.map_variableChange,h,hy]
#print axioms transport_actual_changed_fiber
end Q484.Crystal
