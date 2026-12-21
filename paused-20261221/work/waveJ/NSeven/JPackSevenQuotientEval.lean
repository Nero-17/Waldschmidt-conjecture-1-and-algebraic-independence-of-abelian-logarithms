import JPackSevenSaturated
namespace Q484.PackSeven
noncomputable section

variable {O I : Type} [CommRing O]

def chartEval (a : I → O) (D : Ideal (MvPolynomial I O))
    (h : ∀ x ∈ D, MvPolynomial.aeval a x = 0) :
    (MvPolynomial I O ⧸ D) →+* O :=
  Ideal.Quotient.lift D (MvPolynomial.aeval a).toRingHom (fun x hx => h x hx)

theorem chartEval_X (a : I → O) (D : Ideal (MvPolynomial I O))
    (h : ∀ x ∈ D, MvPolynomial.aeval a x = 0) (i : I) :
    chartEval a D h (Ideal.Quotient.mk D (MvPolynomial.X i)) = a i := by
  change MvPolynomial.aeval a (MvPolynomial.X i : MvPolynomial I O) = a i
  simp

theorem chartEval_C (a : I → O) (D : Ideal (MvPolynomial I O))
    (h : ∀ x ∈ D, MvPolynomial.aeval a x = 0) (ρ : O) :
    chartEval a D h (Ideal.Quotient.mk D (MvPolynomial.C ρ)) = ρ := by
  change MvPolynomial.aeval a (MvPolynomial.C ρ : MvPolynomial I O) = ρ
  simp

end
end Q484.PackSeven
