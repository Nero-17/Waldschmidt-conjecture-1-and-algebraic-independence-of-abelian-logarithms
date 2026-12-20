import Q484.CrystalFull.JetShiftShortCompare
import Q484.CrystalFull.JetShiftStandardODE
namespace Q484.CrystalFull
open Q484.Crystal PowerSeries
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
def TransportLineEndpoint (A B : Polynomial K) (u : K) (T : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ∃ h : (A^3-27*B^2).eval 0 ≠ 0,
    let r := jetStandardBase (σ:=Unit) (RingHom.id K) A B h
    ∃ L : Matrix (Fin 2) (Fin 2) (PowerSeries K), ∃ conv : ∀ i j, L i j ∈ jetConvergent u,
      jetEndpointMatrix u L conv = T ∧ L.map constantCoeff = 1 ∧
      L.map derivative = !![r.α,r.β;-r.k,-r.α] * L

theorem TransportLineEndpoint.unique {A B : Polynomial K} {u : K}
    {T T' : Matrix (Fin 2) (Fin 2) K} (a : TransportLineEndpoint A B u T)
    (b : TransportLineEndpoint A B u T') : T = T' := by
  obtain ⟨h,L,conv,e,init,flow⟩ := a
  obtain ⟨_,L',conv',e',init',flow'⟩ := b
  have eq := trace_transport_path_unique _ _ _ flow init flow' init'
  subst L'
  exact e.symm.trans e'
#print axioms TransportLineEndpoint.unique
end Q484.CrystalFull
