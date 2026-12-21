import JPackSevenQuotientEval
namespace Q484.PackSeven
noncomputable section

variable {O I : Type} [CommRing O]

def integralChartIdeal (S : Set (I → O)) : Ideal (MvPolynomial I O) :=
  ⨅ a : S, RingHom.ker (MvPolynomial.aeval (a.val) : MvPolynomial I O →ₐ[O] O).toRingHom

theorem integralChartIdeal_eval {S : Set (I → O)} {a : I → O} (ha : a ∈ S)
    (x : MvPolynomial I O) (hx : x ∈ integralChartIdeal S) :
    MvPolynomial.aeval a x = 0 := by
  have h : integralChartIdeal S ≤
      RingHom.ker (MvPolynomial.aeval a : MvPolynomial I O →ₐ[O] O).toRingHom :=
    iInf_le (fun t : S =>
      RingHom.ker (MvPolynomial.aeval t.val : MvPolynomial I O →ₐ[O] O).toRingHom) ⟨a,ha⟩
  exact h hx

theorem integralChartIdeal_mem (S : Set (I → O)) (x : MvPolynomial I O) :
    x ∈ integralChartIdeal S ↔ ∀ a ∈ S, MvPolynomial.aeval a x = 0 := by
  constructor
  · exact fun hx a ha => integralChartIdeal_eval ha x hx
  · intro h
    rw [integralChartIdeal, Ideal.mem_iInf]
    exact fun a => h a.val a.property

end
end Q484.PackSeven
