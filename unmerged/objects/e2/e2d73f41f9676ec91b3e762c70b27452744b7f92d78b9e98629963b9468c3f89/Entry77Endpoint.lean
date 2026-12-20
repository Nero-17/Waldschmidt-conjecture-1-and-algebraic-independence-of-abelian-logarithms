import Q484.Katz.Entry77JetShort
import Q484.CrystalFull.TransportLineEndpoint

namespace Q484.Katz
open Q484.CrystalFull
attribute [local instance] powerSeriesCharZero

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]

theorem entry77EndpointShort (u c : K) (A B : Polynomial K)
    (T : Matrix (Fin 2) (Fin 2) K) (h : TransportLineEndpoint A B u T)
    (gauge : ∀ hd : (A^3-27*B^2).eval 0 ≠ 0,
      let r := jetStandardBase (σ:=Unit) (RingHom.id K) A B hd
      let x := PowerSeries.C c + PowerSeries.X
      (2*x*(x-1)) • !![r.α,r.β;-r.k,-r.α] =
        entry77JetJ (PowerSeries K) * entry77GaugeA x * entry77JetJ (PowerSeries K)) :
    ∃ Y : Matrix (Fin 2) (Fin 2) (entry77Ring u),
      Y.map (entry77JetD u c) = entry77GaugeA (entry77X u c) * Y ∧
      Y.map (entry77Center u) = 1 ∧
      Y.map (entry77Endpoint u) = entry77JetJ K * T * entry77JetJ K := by
  obtain ⟨hd,L,conv,endpoint,init,flow⟩ := h
  let r := jetStandardBase (σ:=Unit) (RingHom.id K) A B hd
  exact entry77JetLift u c r.α r.β r.k L conv T endpoint init flow (gauge hd)

#print axioms entry77EndpointShort
end Q484.Katz
