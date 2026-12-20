import Q484.CrystalFull.TransportShort
import Q484.CrystalFull.TransportFrobReference
namespace Q484.Crystal
variable {K : Type*} [Field K]
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

theorem transport_short_graph_square (C S T A P : Mat)
    (bridge : S * C = T) (source : S * P = A * S)
    (hs : IsUnit S) (hc : IsUnit C) :
    C⁻¹ * P * C = T⁻¹ * A * T := by
  have ht : IsUnit T := bridge ▸ hs.mul hc

  have htc : T * C⁻¹ = S := by
    rw [← bridge,mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hc),mul_one]
  apply ht.mul_left_cancel
  rw [← mul_assoc T,← mul_assoc T,htc,source,mul_assoc,bridge,
    ← mul_assoc T,← mul_assoc T,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ht),one_mul]
#print axioms transport_short_graph_square
end Q484.Crystal
