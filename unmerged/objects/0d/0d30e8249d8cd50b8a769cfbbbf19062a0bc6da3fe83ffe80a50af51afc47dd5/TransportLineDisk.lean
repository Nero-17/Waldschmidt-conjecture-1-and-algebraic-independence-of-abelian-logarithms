import Q484.CrystalFull.TransportLineEndpoint
import Q484.CrystalFull.JetShiftDet
import Q484.CrystalFull.TransportTangentFlow
namespace Q484.CrystalFull
open Q484.Crystal PowerSeries
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 2500000
theorem transportLineDisk (A B : Polynomial K)
    (line : ∀ u : K, ‖u‖ < 1 → ∃ T, TransportLineEndpoint A B u T) :
    ∃ h : (A^3-27*B^2).eval 0 ≠ 0,
    let r := jetStandardBase (σ:=Unit) (RingHom.id K) A B h
    ∃ L : Matrix (Fin 2) (Fin 2) (PowerSeries K),
      L.map constantCoeff = 1 ∧ L.map derivative = !![r.α,r.β;-r.k,-r.α] * L ∧ L.det = 1 ∧
      ∀ u : K, ‖u‖ < 1 → ∃ conv : ∀ i j, L i j ∈ jetConvergent u,
        (jetEndpointMatrix u L conv).det = 1 ∧
        ∀ T, TransportLineEndpoint A B u T ↔ jetEndpointMatrix u L conv = T := by
  obtain ⟨_,h,L,_,_,init,flow⟩ := line 0 (by simp)
  refine ⟨h,L,init,flow,trace_transport_det_map _ L flow init (by simp [Matrix.trace_fin_two]),?_⟩
  intro u hu
  obtain ⟨_,_,M,conv,_,init',flow'⟩ := line u hu
  have eq := trace_transport_path_unique _ _ _ flow init flow' init'
  subst M
  refine ⟨conv,jetShiftDet u L conv flow init,?_⟩
  intro T
  have e : TransportLineEndpoint A B u (jetEndpointMatrix u L conv) := ⟨h,L,conv,rfl,init,flow⟩
  exact ⟨fun ht => e.unique ht, fun he => he ▸ e⟩
#print axioms transportLineDisk
end Q484.CrystalFull
