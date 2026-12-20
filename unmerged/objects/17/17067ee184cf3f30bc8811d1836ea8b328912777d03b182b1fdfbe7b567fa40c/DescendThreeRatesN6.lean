import Q484.CrystalFull.TransportLineMarked
namespace Q484.CrystalFull
open PowerSeries
set_option maxHeartbeats 900000
theorem JetMarkedSection.threeRatesN6 {K Ω G : Type} [Field K] [CharZero K] [Field Ω]
    [CharZero Ω] [Algebra K Ω] [AddCommGroup G]
    {X Y b c B α β k l : PowerSeries K}
    (q : JetMarkedSection K Ω G X Y b c B α β)
    (hk : 6*k = c*β) (hl : 2*l = β) :
    derivative X = β*Y*b-2*β*X^2-2*α*X+4*k ∧
    derivative Y = β*(6*X^2-c)*b-(3*α+3*β*X)*Y ∧
    derivative b = (β*X-α)*b-l*Y := by
  obtain ⟨dx,dy,db⟩ := jetTorsionCycle q.D _ _ _ _ q.smooth q.dA q.dB q.P q.curve q.chord q.nz
    q.n q.m q.hn q.hm q.hc q.T q.S q.hT q.hS q.ht q.hs
  refine ⟨q.inj ?_,q.inj ?_,q.inj ?_⟩
  · have ek := congrArg q.ι hk
    simp only [map_mul,map_ofNat] at ek
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,← q.diff,q.hx,q.hy,q.hb,dx]
    linear_combination -(2/3:Ω)*ek
  · simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,← q.diff,q.hx,q.hy,q.hb,dy]
    ring
  · have el := congrArg q.ι hl
    simp only [map_mul,map_ofNat] at el
    simp only [map_sub,map_mul,← q.diff,q.hx,q.hy,q.hb,db]
    linear_combination (q.P q.T).y/2*el
#print axioms JetMarkedSection.threeRatesN6
end Q484.CrystalFull
