import Q484.CrystalFull.JetHeightStandard

namespace Q484.CrystalFull
open MvPolynomial
variable {F K I J ι : Type*} [Field F] [Field K] [CharZero F] [CharZero K]

theorem jetFieldBase_map (φ : F →+* K) (p : Polynomial F) :
    MvPolynomial.map φ (basePolynomial p) = basePolynomial (p.map φ) := by
  unfold basePolynomial
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,Polynomial.map_add,map_add]
  | monomial n a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_X,map_mul,Polynomial.aeval_C,map_pow,Polynomial.aeval_X,
      MvPolynomial.map_X]
    change MvPolynomial.map φ (MvPolynomial.C a) * (MvPolynomial.X false)^n =
      MvPolynomial.C (φ a) * _
    rw [MvPolynomial.map_C]

theorem jetFieldBase_mapReciprocal (φ : F →+* K) (Δ : Polynomial F) :
    MvPolynomial.map φ (baseReciprocal Δ) = baseReciprocal (Δ.map φ) := by
  simp only [baseReciprocal,map_mul,map_neg,map_pow,MvPolynomial.map_X,
    jetFieldBase_map,Polynomial.derivative_map]

theorem jetFieldBase_mapAlpha (φ : F →+* K) (A B : Polynomial F) :
    MvPolynomial.map φ (baseAlpha A B) = baseAlpha (A.map φ) (B.map φ) := by
  norm_num [baseAlpha,jetFieldBase_map,Polynomial.derivative_map,Polynomial.map_ofNat,map_ofNat]

theorem jetFieldBase_mapBeta (φ : F →+* K) (A B : Polynomial F) :
    MvPolynomial.map φ (baseBeta A B) = baseBeta (A.map φ) (B.map φ) := by
  norm_num [baseBeta,jetFieldBase_map,Polynomial.derivative_map,Polynomial.map_ofNat,map_ofNat]

theorem jetFieldSpecialize_map (φ : F →+* K) (w : F)
    (P : MvPolynomial (HorizontalCoordinates ι) F) :
    MvPolynomial.map φ (jetSpecialize w P) =
      jetSpecialize (φ w) (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [jetSpecialize]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,hp]
    rcases i with i | b
    · simp [jetSpecialize,jetSpecializeVars]
    cases b <;> simp [jetSpecialize,jetSpecializeVars]

theorem jetFieldRename_map (φ : F →+* K) (g : I → J) (P : MvPolynomial I F) :
    MvPolynomial.map φ (rename g P) = rename g (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,hp,rename_X,map_X]

theorem jetIntegral_map (φ : F →+* K) {P : MvPolynomial I F}
    (h : P ∈ jetIntegral I (integralClosure ℤ F).toSubring) :
    MvPolynomial.map φ P ∈ jetIntegral I (integralClosure ℤ K).toSubring := by
  intro m
  rw [coeff_map]
  exact IsIntegral.map φ.toIntAlgHom (show IsIntegral ℤ (P.coeff m) from h m)

variable [Fintype ι]

theorem jetStandardField_map_X (φ : F →+* K) (A B : Polynomial F)
    (i : HorizontalCoordinates ι) :
    MvPolynomial.map φ (jetStandardField ι A B (X i)) =
      jetStandardField ι (A.map φ) (B.map φ) (X i) := by
  rw [jetStandardField,jetStandardField,polynomialField_X,polynomialField_X]
  rcases i with ⟨j,t⟩ | b
  · fin_cases t <;> simp [horizontalField,jetFieldRename_map,jetFieldBase_mapAlpha,
      jetFieldBase_mapBeta,jetFieldBase_map,map_ofNat]
  · cases b <;> simp [horizontalField,jetFieldRename_map,jetFieldBase_mapReciprocal,
      Polynomial.map_ofNat]

end Q484.CrystalFull
