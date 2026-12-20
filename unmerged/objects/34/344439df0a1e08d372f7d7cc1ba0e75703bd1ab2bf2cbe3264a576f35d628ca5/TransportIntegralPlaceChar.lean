import Q484.CrystalFull.TransportIntegralPlace
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull
variable {F K : Type} [Field F] [NormedField K] [IsUltrametricDist K] (ι : F →+* K)
theorem transportIntegralPlace_charP (p : ℕ) [Fact p.Prime] (small : ‖(p:K)‖ < 1) :
    CharP (ResidueField (transportIntegralPlace ι)) p := by
  let O := transportIntegralPlace ι
  have h : (p : ResidueField O) = 0 := by
    rw [← map_natCast (residue O),residue_eq_zero_iff]
    change ¬ IsUnit (p:O)
    intro hp
    have eq := (jetModelBall_isUnit_iff _).mp (hp.map (transportIntegralEmbedding ι))
    rw [map_natCast] at eq
    change ‖(traceTransportBall K).subtype (p:traceTransportBall K)‖ = 1 at eq
    rw [map_natCast] at eq
    exact small.ne eq
  have he := CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) h
  rw [← he]
  exact ringChar.charP _
#print axioms transportIntegralPlace_charP
end Q484.Crystal
