import Q484.CrystalFull.TransportLineDisk
import Q484.CrystalFull.JetMarkedSection
namespace Q484.CrystalFull
open Q484.Crystal PowerSeries
set_option maxHeartbeats 2200000
variable {K Ω G : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] [AddCommGroup G]

theorem JetMarkedSection.tangent {X Y b c B α β k l : PowerSeries K}
    (q : JetMarkedSection K Ω G X Y b c B α β)
    (hk : 6*k = c*β) (hl : 2*l = β)
    (L : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (flow : L.map derivative = !![α,β;-k,-α] * L) :
    let H := 6*X^2-c
    let J := !![Y,0; H,0; X,1]
    let D := !![-4*β*X-2*α, β*b, β*Y;
      12*β*X*b-3*β*Y, -3*α-3*β*X, β*H; β*b, -l, β*X-α]
    (J * L).map derivative = D * (J * L) := by
  letI : CharZero (PowerSeries K) := CharZero.of_injective_natCast (fun m n h => by
    have e := congrArg (constantCoeff (R:=K)) h
    simpa using e)
  obtain ⟨dx,dy,_⟩ := jetTorsionCycle q.D _ _ _ _ q.smooth q.dA q.dB q.P q.curve q.chord q.nz
    q.n q.m q.hn q.hm q.hc q.T q.S q.hT q.hS q.ht q.hs
  refine transport_tangent_flow derivative (2*c) B X Y b α β (6*X^2-c) k l ?_ (by ring)
    (by linear_combination 2*hk) hl ?_ ?_ ?_ L flow
  · apply q.inj
    simpa only [map_pow,map_sub,map_mul,map_ofNat,q.hx,q.hy] using q.curve q.T q.ht
  · apply q.inj
    have ek := congrArg q.ι hk
    simp only [map_mul,map_ofNat] at ek
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,← q.diff,q.hx,q.hy,q.hb,dx]
    linear_combination -(2/3:Ω)*ek
  · apply q.inj
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,← q.diff,q.hx,q.hy,q.hb,dy]
    ring
  · apply q.inj
    simp only [← q.diff,map_mul,map_sub,map_neg,map_ofNat,q.dA]
#print axioms JetMarkedSection.tangent
end Q484.CrystalFull
