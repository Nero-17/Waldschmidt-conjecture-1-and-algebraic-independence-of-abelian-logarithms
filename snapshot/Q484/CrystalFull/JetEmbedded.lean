import Q484.CrystalFull.JetCentralTransport
import Q484.CrystalFull.JetEndpointPolynomial

namespace Q484.CrystalFull
open MvPowerSeries
variable {I σ F K : Type*} [Field F] [CharZero F] [Field K] [CharZero K]

noncomputable def jetEval (φ : F →+* K) (g : I → MvPowerSeries (Option σ) K) :=
  MvPolynomial.eval₂Hom (C.comp φ) g

theorem jetEval_map (φ : F →+* K) (g : I → MvPowerSeries (Option σ) K)
    (P : MvPolynomial I F) :
    jetEval φ g P = MvPolynomial.aeval g (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [jetEval]; rfl
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp]
    simp [jetEval]

variable (φ : F →+* K) (g : I → MvPowerSeries (Option σ) K)
    (D : Derivation F (MvPolynomial I F) (MvPolynomial I F))
    (flow : ∀ i, pderiv none (g i) = jetEval φ g (D (MvPolynomial.X i)))
include flow

theorem jetEval_derivative (P : MvPolynomial I F) :
    pderiv none (jetEval φ g P) = jetEval φ g (D P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : D (MvPolynomial.C a) = 0 := D.map_algebraMap a
    rw [h,map_zero]
    simp [jetEval]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    have hx : jetEval φ g (MvPolynomial.X i) = g i := by simp [jetEval]
    rw [map_mul,Derivation.leibniz,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hp,hx,flow]

theorem jetEval_iterate (P : MvPolynomial I F) (d : Option σ →₀ ℕ)
    (hd : d none = 0) (n : ℕ) :
    coeff d (jetEval φ g (D^[n] P)) =
      coeff (d + Finsupp.single none n) (jetEval φ g P) * (n.factorial : K) := by
  classical
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih,← jetEval_derivative φ g D flow,coeff_pderiv,
      Finsupp.add_apply,hd,Finsupp.single_eq_same,zero_add,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_succ,add_assoc,← Finsupp.single_add]
    ring

theorem jetEval_transport (P : MvPolynomial I F) (d : Option σ →₀ ℕ)
    (hd : d none = 0) (u : F) (H : ℕ) :
    coeff d (jetEval φ g (transportPolynomial D P u H)) =
      finiteJet (MvPolynomial.map φ P) g d (φ u) H := by
  unfold transportPolynomial finiteJet
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hc (a : F) : jetEval φ g (MvPolynomial.C a) = C (φ a) := by simp [jetEval]
  rw [map_mul,hc,coeff_C_mul,jetEval_iterate φ g D flow P d hd,
    map_div₀,map_pow,map_natCast,jetEval_map]
  change φ u ^ n / (n.factorial:K) *
    (coeff (d + Finsupp.single none n) (MvPolynomial.aeval g (MvPolynomial.map φ P)) *
      (n.factorial:K)) =
    coeff (d + Finsupp.single none n) (MvPolynomial.aeval g (MvPolynomial.map φ P)) * φ u ^ n
  have hn : (n.factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

end Q484.CrystalFull
