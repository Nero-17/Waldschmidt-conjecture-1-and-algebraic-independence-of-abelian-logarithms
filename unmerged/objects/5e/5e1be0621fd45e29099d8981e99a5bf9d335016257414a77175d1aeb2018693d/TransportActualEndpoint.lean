import Q484.CrystalFull.TransportActualChange
import Q484.CrystalFull.TransportActualFiber
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {R K O T F : Type*} [CommRing R] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CommRing O] [IsLocalRing O] [CommRing T]
    [Field F] [DecidableEq F] [IsAlgClosed F] [Infinite F] [Algebra O F]
set_option maxHeartbeats 2000000

theorem transport_actual_endpoint (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1)
    (L : WeierstrassCurve R) (α : O →+* traceTransportBall K) [IsLocalHom α]
    (j : T →+* O) (V : WeierstrassCurve T) [V.IsElliptic]
    (v : VariableChange T) (Y₀ Y : WeierstrassCurve (ResidueField O))
    (hd : (V.map j).map (residue O) = Y₀) (h : v.map ((residue O).comp j) • Y₀ = Y)
    (hy : Y.map (ResidueField.map α) =
      L.map ((residue (traceTransportBall K)).comp (f.codRestrict (traceTransportBall K) hf))) :
    let A := V.map j
    let A' := v.map j • A
    let D := A.map (algebraMap O F)
    let D' := A'.map (algebraMap O F)
    let w := v.map ((algebraMap O F).comp j)
    ∃ s : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1},
      A'.map α = (jetModelUniversal L).map (traceIntegralEval f hf s.val s.property) ∧
      (∀ i, s.val i = (traceTransportBall K).subtype (jetModelCoeffs (A'.map α) i) -
        f (jetModelCoeffs L i)) ∧
      w • D = D' ∧
      ∃ e : D.toAffine.Point ≃+ D'.toAffine.Point,
        (∀ x : D.toAffine.Point, x ≠ 0 →
          affineCoords D'.toAffine (e x) false = traceChangeX w (affineCoords D.toAffine x false) ∧
          affineCoords D'.toAffine (e x) true = traceChangeY w (affineCoords D.toAffine x false)
            (affineCoords D.toAffine x true)) ∧ traceLinearCoords e ∧ traceLinearCoords e.symm := by
  intro A A' D D' w
  have he : (v.map j).map (residue O) • A.map (residue O) = Y := by
    rw [show A.map (residue O) = Y₀ from hd]
    exact h
  obtain ⟨s,hs,hc⟩ := transport_actual_changed_fiber f hf L α A (v.map j) Y he hy
  have hw : w • D = D' := by
    change w • D = (v.map j • A).map (algebraMap O F)
    rw [← WeierstrassCurve.map_variableChange]
    rfl
  exact ⟨s,hs,hc,hw,transport_actual_change_to D w D' hw⟩
#print axioms transport_actual_endpoint
end Q484.Crystal
