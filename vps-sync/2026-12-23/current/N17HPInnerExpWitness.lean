import Q484Recovery140Cond
import Q484Recovery146Cond
import Q484.HeightGrid.HExp

namespace Q484.Native1421
open PowerSeries Finset
noncomputable section

variable {K : Type} [Field K] [CharZero K]

/- TeX 1944–57. The scalar series S remains the original input.
The formal substitution needs no norm, convergence or torsion hypothesis. -/
def n17Inner (g₂ : K) (x : Fin 3 → K) : PowerSeries K :=
  PowerSeries.mk (fun n => MvPolynomial.eval x (hpInner146 g₂ n))

def n17Exp (A : PowerSeries K) : PowerSeries K :=
  (PowerSeries.exp K).subst A

theorem n17Exp_normed {L : Type} [NormedField L] [CharZero L] (A : PowerSeries L) :
    n17Exp A = Q484.HeightGrid.hExpSeries A := rfl

def n17Rec (A E : PowerSeries K) : Prop :=
  ∀ n : ℕ, ((n : K)+1) * coeff (n+1) E =
    ∑ i ∈ range (n+1), ((i : K)+1) * coeff (i+1) A * coeff (n-i) E

private theorem n17Exp_spec (A : PowerSeries K) (ha : constantCoeff A = 0) :
    constantCoeff (n17Exp A) = 1 ∧ n17Rec A (n17Exp A) := by
  have hd : PowerSeries.derivative (n17Exp A) =
      PowerSeries.derivative A * n17Exp A := by
    unfold n17Exp
    rw [derivative_subst (HasSubst.of_constantCoeff_zero' ha), derivative_exp, mul_comm]
  constructor
  · unfold n17Exp
    rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero ha,
      constantCoeff_exp, map_one]
  intro n
  rw [mul_comm, ← coeff_derivative, hd, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro i _
  rw [coeff_derivative, mul_comm (coeff (i+1) A)]

private theorem n17Rec_unique (A E Y : PowerSeries K)
    (he : constantCoeff E = 1) (hy : constantCoeff Y = 1)
    (re : n17Rec A E) (ry : n17Rec A Y) : Y = E := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hy, he]
    | succ m =>
      have hn : (m : K) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
      apply mul_left_cancel₀ hn
      rw [ry m, re m]
      apply sum_congr rfl
      intro i _
      rw [ih (m-i) (by omega)]

theorem n17HPInnerExpWitness (g₂ : K) (x : Fin 3 → K)
    (S : PowerSeries K) (hs : constantCoeff S = 1) :
    let A := n17Inner g₂ x
    ∃ E : PowerSeries K, E = n17Exp A ∧ constantCoeff E = 1 ∧ n17Rec A E ∧
      (∀ Y : PowerSeries K, constantCoeff Y = 1 → n17Rec A Y → Y = E) ∧
      coeff 1 E = -x 2 ∧ 2 * coeff 2 E = (x 2)^2 - x 0 ∧
      IsUnit (S * E) ∧ S * E * (S * E)⁻¹ = 1 ∧
      constantCoeff ((S * E)⁻¹) = 1 ∧
      ∀ n : ℕ, coeff (n+1) ((S * E)⁻¹) =
        -(∑ z ∈ antidiagonal (n+1),
          if z.2 < n+1 then coeff z.1 (S * E) * coeff z.2 ((S * E)⁻¹) else 0) := by
  intro A
  obtain ⟨h0,h1,_,h2,_⟩ := hpInner146_initial g₂
  have ca (n : ℕ) : coeff n A = MvPolynomial.eval x (hpInner146 g₂ n) := by
    exact coeff_mk _ _
  have ha : constantCoeff A = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,ca,h0,map_zero]
  have a1 : coeff 1 A = -x 2 := by rw [ca,h1,map_neg,MvPolynomial.eval_X]
  have a2 : 2 * coeff 2 A = -x 0 := by
    rw [ca]
    have e := congrArg (MvPolynomial.eval x) h2
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
      map_neg, MvPolynomial.eval_X] at e
    exact e
  let E := n17Exp A
  obtain ⟨he,re⟩ : constantCoeff E = 1 ∧ n17Rec A E := n17Exp_spec A ha
  have e0 : coeff 0 E = 1 := (coeff_zero_eq_constantCoeff_apply E).trans he
  have e1 : coeff 1 E = -x 2 := by
    have h := re 0
    simpa [e0,a1] using h
  have e2 : 2 * coeff 2 E = (x 2)^2 - x 0 := by
    have h := re 1
    norm_num [Finset.sum_range_succ,e0,e1,a1,a2] at h
    linear_combination h
  exact ⟨E,rfl,he,re,fun Y hy ry => n17Rec_unique A E Y he hy re ry,e1,e2,
    Q484.HeightDisk.recovery140_hp_factor S E hs he⟩

#print axioms n17HPInnerExpWitness
end
end Q484.Native1421
