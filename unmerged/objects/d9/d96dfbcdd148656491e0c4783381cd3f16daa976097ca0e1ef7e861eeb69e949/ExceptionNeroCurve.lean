import Q484.Crystal.ExceptionFourPeter
namespace Q484.Crystal
open Polynomial
noncomputable section
variable {K : Type} [Field K]

private def curvePair (n : ℕ) (p : K[X][X]) (q : K[X]) : Prop :=
  ∀ j, (p.coeff j).natDegree ≤ n ∧ (p.coeff j).coeff n = q.coeff j

private theorem curveStep {n : ℕ} {p : K[X][X]} {q : K[X]} (h : curvePair n p q)
    (a b c d : K) :
    curvePair (n+1) ((C (X*C a+C b)+C (X*C c+C d)*X)*p) ((C a+C c*X)*q) := by
  have aux (u v : K) (j : ℕ) :
      ((X*C u+C v)*p.coeff j).natDegree ≤ n+1 ∧
      ((X*C u+C v)*p.coeff j).coeff (n+1) = u * q.coeff j := by
    rw [add_mul,mul_assoc]
    constructor
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_mul_le).trans ?_
        rw [natDegree_X,add_comm]
        exact Nat.add_le_add_right (natDegree_C_mul_le _ _ |>.trans (h j).1) _
      · exact (natDegree_C_mul_le _ _).trans ((h j).1.trans (Nat.le_succ _))
    · rw [coeff_add,coeff_X_mul,coeff_C_mul,coeff_C_mul,(h j).2,
          coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (h j).1),mul_zero,add_zero]
  intro j
  rw [add_mul,add_mul,mul_assoc (C (X*C c+C d)),mul_assoc (C c)]
  cases j with
  | zero =>
    simp only [coeff_add,coeff_C_mul,coeff_X_mul_zero,mul_zero,add_zero]
    exact aux a b 0
  | succ j =>
    simp only [coeff_add,coeff_C_mul,coeff_X_mul]
    exact ⟨(natDegree_add_le _ _).trans (max_le (aux a b _).1 (aux c d _).1),
      by rw [(aux a b _).2,(aux c d _).2]⟩

theorem exceptionNeroCurve (z y : K) (n i j : ℕ) (hi : i ≤ n) (_hj : j ≤ n) :
    ∃ p : Polynomial K, p.natDegree ≤ n ∧ p.coeff n = fourPeterEntry !![1,y;z,z*y] n i j ∧
      ∀ t : K, p.eval t = fourPeterEntry !![t,t*y-1;t*z+1,t*z*y+y-z] n i j := by
  let M : Matrix (Fin 2) (Fin 2) K[X] :=
    !![X*C 1+C 0,X*C y+C (-1); X*C z+C 1,X*C (z*y)+C (y-z)]
  refine ⟨fourPeterEntry M n i j, ?_⟩
  have hh (k l : ℕ) :
      curvePair (k+l)
        ((C (M 0 0)+C (M 0 1)*X)^k * (C (M 1 0)+C (M 1 1)*X)^l)
        ((C (1:K)+C y*X)^k * (C z+C (z*y)*X)^l) := by
    induction k with
    | zero =>
      simp only [pow_zero,one_mul,zero_add]
      induction l with
      | zero =>
        intro m
        by_cases hm : m = 0 <;> simp [coeff_one,hm]
      | succ l ih =>
        rw [pow_succ',pow_succ']
        exact curveStep ih z 1 (z*y) (y-z)
    | succ k ih =>
      rw [Nat.succ_add,pow_succ',pow_succ',mul_assoc,mul_assoc (C (1:K)+C y*X)]
      exact curveStep ih 1 0 y (-1)
  have H := hh (n-i) i
  rw [Nat.sub_add_cancel hi] at H
  refine ⟨(H j).1,(H j).2,?_⟩
  intro t
  change evalRingHom t (fourPeterEntry M n i j) = _
  rw [fourPeterMap]
  have he : M.map (evalRingHom t) = !![t,t*y-1;t*z+1,t*z*y+y-z] := by
    ext r s
    fin_cases r <;> fin_cases s <;> simp [M] <;> ring
  rw [he]

#print axioms exceptionNeroCurve
end
end Q484.Crystal


