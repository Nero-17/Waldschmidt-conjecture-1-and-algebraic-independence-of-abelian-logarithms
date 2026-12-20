import Q484.CrystalFull.JetCommon

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ I F : Type*} [Field F] [CharZero F]

theorem jet_derivation_eval (D : Derivation F (MvPolynomial I F) (MvPolynomial I F))
    (g : I → MvPowerSeries (Option σ) F)
    (flow : ∀ i, pderiv none (g i) = MvPolynomial.aeval g (D (MvPolynomial.X i)))
    (P : MvPolynomial I F) :
    pderiv none (MvPolynomial.aeval g P) = MvPolynomial.aeval g (D P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    change pderiv none (MvPolynomial.aeval g (algebraMap F (MvPolynomial I F) a)) =
      MvPolynomial.aeval g (D (algebraMap F (MvPolynomial I F) a))
    rw [AlgHom.commutes,Derivation.map_algebraMap,Derivation.map_algebraMap,map_zero]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,Derivation.leibniz,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hp,MvPolynomial.aeval_X,flow]

theorem jet_derivation_coeff (D : Derivation F (MvPolynomial I F) (MvPolynomial I F))
    (g : I → MvPowerSeries (Option σ) F)
    (flow : ∀ i, pderiv none (g i) = MvPolynomial.aeval g (D (MvPolynomial.X i)))
    (P : MvPolynomial I F) (d : Option σ →₀ ℕ) (hd : d none = 0) (n : ℕ) :
    coeff d (MvPolynomial.aeval g (D^[n] P)) =
      coeff (d + Finsupp.single none n) (MvPolynomial.aeval g P) * (n.factorial : F) := by
  classical
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih,← jet_derivation_eval D g flow,coeff_pderiv,
      Finsupp.add_apply,hd,Finsupp.single_eq_same,zero_add,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_succ,add_assoc,← Finsupp.single_add]
    ring

theorem jetLayer_eq_iterated (D : Derivation F (MvPolynomial I F) (MvPolynomial I F))
    (g : I → MvPowerSeries (Option σ) F)
    (flow : ∀ i, pderiv none (g i) = MvPolynomial.aeval g (D (MvPolynomial.X i)))
    (P : MvPolynomial I F) (d : Option σ →₀ ℕ) (hd : d none = 0) (u : F) (n : ℕ) :
    jetLayer P g d u n = u^n / (n.factorial : F) *
      coeff d (MvPolynomial.aeval g (D^[n] P)) := by
  rw [jet_derivation_coeff D g flow P d hd]
  change coeff (d + Finsupp.single none n) (MvPolynomial.aeval g P) * u^n = _
  have hn : (n.factorial : F) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

end Q484.CrystalFull
