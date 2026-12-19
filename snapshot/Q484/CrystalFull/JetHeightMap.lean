import Q484.CrystalFull.JetHeightBaseMap

namespace Q484.CrystalFull
open MvPolynomial
variable {F K I ι : Type*} [Field F] [Field K] [CharZero F] [CharZero K] [Fintype ι]

theorem jetFieldDerivation_map (φ : F →+* K)
    (D : Derivation F (MvPolynomial I F) (MvPolynomial I F))
    (E : Derivation K (MvPolynomial I K) (MvPolynomial I K))
    (h : ∀ i, MvPolynomial.map φ (D (X i)) = E (X i))
    (P : MvPolynomial I F) :
    MvPolynomial.map φ (D P) = E (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hd : D (C a) = 0 := D.map_algebraMap a
    have he : E (C (φ a)) = 0 := E.map_algebraMap (φ a)
    rw [hd,map_zero,map_C,he]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    simp only [Derivation.leibniz,smul_eq_mul,map_mul,map_add,map_X,hp,h]

theorem jetFieldTransport_map (φ : F →+* K)
    (D : Derivation F (MvPolynomial I F) (MvPolynomial I F))
    (E : Derivation K (MvPolynomial I K) (MvPolynomial I K))
    (h : ∀ i, MvPolynomial.map φ (D (X i)) = E (X i))
    (P : MvPolynomial I F) (u : F) (H : ℕ) :
    MvPolynomial.map φ (transportPolynomial D P u H) =
      transportPolynomial E (MvPolynomial.map φ P) (φ u) H := by
  have it (n : ℕ) : MvPolynomial.map φ (D^[n] P) = E^[n] (MvPolynomial.map φ P) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
        jetFieldDerivation_map φ D E h,ih]
  simp only [transportPolynomial,map_sum,map_mul,map_C,map_div₀,map_pow,map_natCast,it]

theorem jetStandardTransport.map (φ : F →+* K) (A B : Polynomial F)
    (f : MvPolynomial (ι × Fin 3) F) (u : F) (H : ℕ) :
    MvPolynomial.map φ (jetStandardTransport A B f u H) =
      jetStandardTransport (A.map φ) (B.map φ) (MvPolynomial.map φ f) (φ u) H := by
  have ev (p : Polynomial F) : (p.map φ).eval 0 = φ (p.eval 0) := by
    rw [← map_zero φ,Polynomial.eval_map_apply]
  have e : ((A.map φ)^3-27*(B.map φ)^2).eval 0 = φ ((A^3-27*B^2).eval 0) := by
    rw [← ev]
    simp [Polynomial.map_ofNat]
  unfold jetStandardTransport centralTransport
  rw [jetFieldSpecialize_map,map_inv₀,e,
    jetFieldTransport_map φ _ _ (jetStandardField_map_X φ A B),jetFieldRename_map]

theorem jetStandardTransport.map_integral (φ : F →+* K) (A B : Polynomial F)
    (f : MvPolynomial (ι × Fin 3) F) (u : F) (H den : ℕ)
    (h : C (den:F) * jetStandardTransport A B f u H ∈
      jetIntegral _ (integralClosure ℤ F).toSubring) :
    C (den:K) * jetStandardTransport (A.map φ) (B.map φ) (MvPolynomial.map φ f) (φ u) H ∈
      jetIntegral _ (integralClosure ℤ K).toSubring := by
  have hi := jetIntegral_map φ h
  rw [map_mul,map_C,map_natCast,jetStandardTransport.map] at hi
  exact hi

end Q484.CrystalFull
