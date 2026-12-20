import Q484.CrystalFull.TransportDenominator
import Q484.CrystalFull.TransportDifferentialIdeal

namespace Q484.Crystal
open Polynomial KaehlerDifferential
variable {k A U : Type*} [Field k] [CharZero k] [CommRing A] [CommRing U] [Algebra k A]
  [Algebra k U] [Algebra A U] [IsScalarTower k A U]
set_option maxHeartbeats 1400000

theorem transport_primitive_descent (M : Submonoid A) [IsLocalization M U]
    (δ : Derivation k A A) (x : A) (hc : IsCoprime (δ x) (δ (δ x)))
    (hm : ∀ s : M, ∃ P : k[X], P ≠ 0 ∧ s.val ∣ aeval x P)
    (z : U) (w : Ω[A⁄k]) (hz : KaehlerDifferential.map k k A U w = D k U z) :
    ∃ b : A, z = algebraMap A U b := by
  obtain ⟨⟨p,s⟩,hs⟩ := IsLocalization.surj M z
  change z * algebraMap A U s.val = algebraMap A U p at hs
  obtain ⟨P,hp,q,hq⟩ := hm s
  have ht := transport_differential_top δ (transportDenominator A z)
    (transport_denominator_stable M δ z w hz) x hc P hp (by
      rw [hq,mul_comm]
      exact Ideal.mul_mem_left _ _ (show s.val ∈ transportDenominator A z from
        ⟨p,by rw [mul_comm,hs]⟩))
  obtain ⟨b,hb⟩ := (Ideal.eq_top_iff_one (transportDenominator A z)).mp ht
  exact ⟨b,by simpa using hb⟩

theorem transport_primitive_away (δ : Derivation k A A) (x : A)
    (hc : IsCoprime (δ x) (δ (δ x))) (d : A)
    (P : k[X]) (hp : P ≠ 0) (hd : d ∣ aeval x P) [IsLocalization.Away d U]
    (z : U) (w : Ω[A⁄k]) (hz : KaehlerDifferential.map k k A U w = D k U z) :
    ∃ b : A, z = algebraMap A U b := by
  refine transport_primitive_descent (.powers d) δ x hc ?_ z w hz
  rintro ⟨s,n,rfl⟩
  exact ⟨P^n,pow_ne_zero _ hp,by rw [map_pow]; exact pow_dvd_pow_of_dvd hd n⟩

end Q484.Crystal
