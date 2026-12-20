import Q484.Crystal.KahlerLocal

namespace Q484.Crystal
open KaehlerDifferential
variable {k A U : Type*} [CommRing k] [CommRing A] [CommRing U] [Algebra k A]
  [Algebra k U] [Algebra A U] [IsScalarTower k A U]
local notation "ι" => algebraMap A U
local notation "φ" => KaehlerDifferential.map k k A U
set_option maxHeartbeats 1600000

def transportDenominator (A : Type*) [CommRing A] [Algebra A U] (z : U) : Ideal A where
  carrier := {a | ∃ b : A, algebraMap A U a*z = algebraMap A U b}
  zero_mem' := ⟨0,by rw [map_zero,zero_mul]⟩
  add_mem' := by
    rintro a c ⟨b,hb⟩ ⟨d,hd⟩
    exact ⟨b+d,by rw [map_add,map_add,add_mul,hb,hd]⟩
  smul_mem' := by
    rintro a c ⟨b,hb⟩
    exact ⟨a*b,by rw [smul_eq_mul,map_mul,map_mul,mul_assoc,hb]⟩

theorem transport_denominator_stable (M : Submonoid A) [IsLocalization M U]
    (δ : Derivation k A A) (z : U) (w : Ω[A⁄k]) (hz : φ w = D k U z)
    (a : A) (ha : a ∈ transportDenominator A z) : δ a ∈ transportDenominator A z := by
  obtain ⟨b,hb⟩ := ha
  obtain ⟨⟨p,s⟩,hs⟩ := IsLocalization.surj M z
  change z * ι s.val = ι p at hs
  have eq : φ (p • D k A a) = φ (s.val • (D k A b - a • w)) := by
    rw [map_smul,map_smul,map_sub,map_smul,KaehlerDifferential.map_D,
      KaehlerDifferential.map_D,← hb,Derivation.leibniz,hz,← algebraMap_smul U a,
      add_sub_cancel_left,← algebraMap_smul U p,← algebraMap_smul U s.val,← hs,
      mul_comm,mul_smul]
  obtain ⟨t,ht⟩ := (IsLocalizedModule.eq_iff_exists M φ).mp eq
  have e : ι (p * δ a) = ι (s.val * (δ b - a * δ.liftKaehlerDifferential w)) := by
    apply (IsLocalization.eq_iff_exists M U).mpr
    refine ⟨t,?_⟩
    change t.val • (p • D k A a) = t.val • (s.val • (D k A b - a • w)) at ht
    simpa only [map_smul,map_sub,smul_eq_mul,Derivation.liftKaehlerDifferential_comp_D]
      using congrArg δ.liftKaehlerDifferential ht
  refine ⟨δ b - a * δ.liftKaehlerDifferential w,?_⟩
  apply (IsLocalization.map_units U s).mul_left_cancel
  rw [map_mul,map_mul,← hs] at e
  convert e using 1
  ring

end Q484.Crystal
