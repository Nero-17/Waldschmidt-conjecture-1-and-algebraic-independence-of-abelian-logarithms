import Q484.CrystalFull.TransportIntegralMapsCharts
namespace Q484.Crystal
variable {O : Type*} [CommRing O]
theorem transport_integral_opens_ne (W : WeierstrassCurve.Affine O) [Nontrivial O]
    (B : pdInfinityRing W) (cp : IsCoprime (traceFrobZ W) B) : B ≠ 0 := by
  obtain ⟨g,_,gz⟩ := trace_infinity_point W (0:O) (0:O) (by simp [pdInfinityEq])
  intro hb
  obtain ⟨a,b,h⟩ := cp
  have hh := congrArg g h
  rw [map_add,map_mul,map_mul,gz,hb,map_zero,mul_zero,mul_zero,add_zero,map_one] at hh
  exact zero_ne_one hh
#print axioms transport_integral_opens_ne
end Q484.Crystal
