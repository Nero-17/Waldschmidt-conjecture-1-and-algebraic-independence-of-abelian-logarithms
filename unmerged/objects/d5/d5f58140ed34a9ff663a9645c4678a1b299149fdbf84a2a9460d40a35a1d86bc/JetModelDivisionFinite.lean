import Q484.CrystalFull.JetModelDivisionIdeal
namespace Q484.CrystalFull
open WeierstrassCurve.Affine
set_option maxHeartbeats 1200000
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

open Polynomial in
theorem jetModelIntegralOrdinate (W : WeierstrassCurve A) (x y : B)
    (h : (W.map (algebraMap A B)).toAffine.Equation x y) (hx : IsIntegral A x) :
    IsIntegral A y := by
  let S := integralClosure A B
  let t : S := ⟨x,hx⟩
  let V := W.map (algebraMap A S)
  let q : S[X] := X^2 + (C (V.a₁*t + V.a₃)*X -
    C (t^3 + (V.a₂*t^2 + V.a₄*t + V.a₆)))
  have hq : q.Monic := by
    apply monic_X_pow_add
    compute_degree!
  apply isIntegral_trans (A := S) y
  refine ⟨q,hq,?_⟩
  rw [equation_iff'] at h
  rw [← aeval_def]
  simp only [q,map_add,map_pow,map_mul,map_sub,aeval_C,aeval_X,V,WeierstrassCurve.map,
    ← IsScalarTower.algebraMap_apply A S B] at *
  change y^2 + ((algebraMap A B W.a₁*x + algebraMap A B W.a₃)*y -
    (x^3 + (algebraMap A B W.a₂*x^2 + algebraMap A B W.a₄*x + algebraMap A B W.a₆))) = 0
  linear_combination h

open MvPolynomial in
theorem jetModelDivisionFinite (W : WeierstrassCurve A) [Nontrivial A] (N : ℕ)
    (unit : IsUnit (N:A)) : Module.Finite A (MvPolynomial Bool A ⧸ jetModelDivisionIdeal W N) := by
  let I := jetModelDivisionIdeal W N
  let S := MvPolynomial Bool A ⧸ I
  let q := Ideal.Quotient.mkₐ A I
  let v := fun i : Bool => q (X i)
  have eq : aeval v = q := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
  have he : (W.map (algebraMap A S)).toAffine.Equation (v false) (v true) :=
    (jetModelEquationPolynomial_eval W v).mp (by
      rw [eq]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)))
  have hd : aeval v (jetModelDivisionPolynomial W N) = 0 := by
    rw [eq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hz : Polynomial.aeval (v false) (W.ΨSq N) = 0 := by
    have h := jetModelDivisionPolynomial_sq W v N he
    rw [hd,zero_pow (by decide : 2 ≠ 0),WeierstrassCurve.map_ΨSq,Polynomial.eval_map] at h
    exact h.symm
  have hn : ((N:ℤ):A) ≠ 0 := by rw [Int.cast_natCast]; exact unit.ne_zero
  have hu : IsUnit (W.ΨSq N).leadingCoeff := by
    rw [W.leadingCoeff_ΨSq hn,Int.cast_natCast]
    exact unit.pow 2
  have hx : IsIntegral A (v false) := by
    have h := (isIntegral_leadingCoeff_smul _ _ hz).smul (↑(hu.unit⁻¹) : A)
    rw [smul_smul,show (↑(hu.unit⁻¹) : A) * (W.ΨSq N).leadingCoeff = 1 from hu.unit.inv_val,
      one_smul] at h
    exact h
  have hv : ∀ i, IsIntegral A (v i) := by
    intro i
    cases i
    · exact hx
    · exact jetModelIntegralOrdinate W _ _ he hx
  haveI : Algebra.IsIntegral A S := by
    constructor
    intro z
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    change IsIntegral A (q p)
    induction p using MvPolynomial.induction_on with
    | C a => rw [show q (C a) = algebraMap A S a from q.commutes a]; exact isIntegral_algebraMap
    | add p r hp hr => rw [map_add]; exact hp.add hr
    | mul_X p i hp => rw [map_mul]; exact hp.mul (hv i)
  exact Algebra.IsIntegral.finite (R := A) (A := S)
end Q484.CrystalFull
