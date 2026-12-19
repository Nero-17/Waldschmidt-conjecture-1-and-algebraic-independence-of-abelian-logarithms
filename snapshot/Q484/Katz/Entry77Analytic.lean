import Q484.Katz.Entry77Jet

namespace Q484.Katz
open Q484.CrystalFull PowerSeries
noncomputable section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] (u δ : K)

theorem entry77Rescale_terms (f : PowerSeries K) :
    jetEndpointTerm u (rescale δ f) = jetEndpointTerm (δ*u) f := by
  funext n
  simp only [jetEndpointTerm,coeff_rescale,mul_pow]
  ring

theorem entry77Rescale_mem (f : PowerSeries K) :
    rescale δ f ∈ entry77Ring u ↔ f ∈ entry77Ring (δ*u) := by
  change Summable (jetEndpointTerm u (rescale δ f)) ↔ Summable (jetEndpointTerm (δ*u) f)
  rw [entry77Rescale_terms]

def entry77Rescale : entry77Ring (δ*u) →ₐ[K] entry77Ring u where
  toFun f := ⟨rescale δ f.val,(entry77Rescale_mem u δ f.val).mpr f.property⟩
  map_zero' := Subtype.ext (map_zero (rescale δ))
  map_one' := Subtype.ext (map_one (rescale δ))
  map_add' f g := Subtype.ext (map_add (rescale δ) f.val g.val)
  map_mul' f g := Subtype.ext (map_mul (rescale δ) f.val g.val)
  commutes' x := by
    apply Subtype.ext
    change rescale δ (C x) = C x
    ext n
    cases n <;> simp [coeff_rescale,coeff_C]

theorem entry77Rescale_center (f : entry77Ring (δ*u)) :
    entry77Center u (entry77Rescale u δ f) = entry77Center (δ*u) f := by
  change constantCoeff (rescale δ f.val) = constantCoeff f.val
  rw [← coeff_zero_eq_constantCoeff,coeff_rescale,pow_zero,one_mul]

theorem entry77Rescale_endpoint (f : entry77Ring (δ*u)) :
    entry77Endpoint u (entry77Rescale u δ f) = entry77Endpoint (δ*u) f := by
  change (∑' n, jetEndpointTerm u (rescale δ f.val) n) = ∑' n, jetEndpointTerm (δ*u) f.val n
  rw [entry77Rescale_terms]

#print axioms entry77Rescale_center
#print axioms entry77Rescale_endpoint
end
end Q484.Katz
