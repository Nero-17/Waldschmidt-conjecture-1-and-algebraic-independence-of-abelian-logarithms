import Q484.Crystal.ExceptionFourLeakList

namespace Q484.Crystal
open MvPolynomial
noncomputable section
variable {I K : Type} [Field K] [DecidableEq I]
local notation "P" => MvPolynomial (I × Fin 2) K
local notation "D" => ((I ⊕ I) × Fin 2 →₀ ℕ)

def fourCGSpecialize (a : I × Fin 2 → K) :
    MvPolynomial ((I ⊕ I) × Fin 2) K →ₐ[K] P :=
  aeval fun z => Sum.elim (fun i => C (a (i,z.2))) (fun i => X (i,z.2)) z.1

private def leftDeg (d : D) (i : I) := d (.inl i,0) + d (.inl i,1)
private def rightDeg (d : D) (i : I) := d (.inr i,0) + d (.inr i,1)

private theorem fourCGMonomial (d : D) (c : K) :
    ∃ (l : List (I × Fin 2)) (g : P), fourLeakCount l = leftDeg d ∧
      FourEulerHom (rightDeg d) g ∧
      ∀ a, fourCGSpecialize a (monomial d c) = (l.map a).prod • g := by
  classical
  induction d using Finsupp.induction with
  | zero =>
    refine ⟨[], C c, ?_, ?_, ?_⟩
    · funext i; simp [fourLeakCount,leftDeg]
    · intro m hm i
      have ne := mem_support_iff.mp hm
      by_cases h : m = 0
      · subst m; simp [rightDeg]
      · simp [coeff_C,h,Ne.symm h] at ne
    · intro a; simp [fourCGSpecialize]
  | single_add z n d _ hn ih =>
    clear hn
    induction n with
    | zero => simpa using ih
    | succ n step =>
      let m := Finsupp.single z n + d
      have eq : Finsupp.single z (n+1) + d = Finsupp.single z 1 + m := by
        unfold m
        rw [add_comm n,Finsupp.single_add,add_assoc]
      rw [eq]
      obtain ⟨l,g,hc,hg,he⟩ := step
      change fourLeakCount l = leftDeg m at hc
      change FourEulerHom (rightDeg m) g at hg
      have he' (a : I × Fin 2 → K) :
          fourCGSpecialize a (monomial (Finsupp.single z 1 + m) c) =
            fourCGSpecialize a (X z) * ((l.map a).prod • g) := by
        rw [monomial_single_add,pow_one,map_mul]
        exact congrArg (fun p => fourCGSpecialize a (X z) * p) (he a)
      obtain ⟨i,b⟩ := z
      cases i with
      | inl i =>
        refine ⟨(i,b)::l,g,?_,?_,?_⟩
        · rw [fourLeakCount,hc]
          funext k
          by_cases e : k = i
          · subst k; fin_cases b <;> simp [leftDeg,fourEulerUp] <;> omega
          · simp [leftDeg,fourEulerUp,Finsupp.single_apply,e,Ne.symm e]
        · have h : rightDeg (Finsupp.single (Sum.inl i,b) 1 + m) = rightDeg m := by
            funext k
            simp [rightDeg,Finsupp.single_apply]
          rw [h]
          exact hg
        · intro a
          rw [he']
          simp [fourCGSpecialize, MvPolynomial.smul_eq_C_mul,mul_assoc]
      | inr i =>
        refine ⟨l,X (i,b) * g,?_,?_,?_⟩
        · have h : leftDeg (Finsupp.single (Sum.inr i,b) 1 + m) = leftDeg m := by
            funext k
            simp [leftDeg,Finsupp.single_apply]
          rw [h]
          exact hc
        · have h : rightDeg (Finsupp.single (Sum.inr i,b) 1 + m) =
              fourEulerUp (rightDeg m) i := by
            funext k
            by_cases e : k = i
            · subst k; fin_cases b <;> simp [rightDeg,fourEulerUp] <;> omega
            · simp [rightDeg,fourEulerUp,Finsupp.single_apply,e,Ne.symm e]
          rw [h]
          exact hg.mulX i b
        · intro a
          rw [he']
          simp [fourCGSpecialize, MvPolynomial.smul_eq_C_mul,mul_left_comm]

theorem fourCGInverse {j q : I → ℕ} (Q : MvPolynomial ((I ⊕ I) × Fin 2) K)
    (h : FourEulerHom (Sum.elim j q) Q) :
    ∃ (l : D → List (I × Fin 2)) (g : D → P),
      (∀ d ∈ Q.support, fourLeakCount (l d) = j ∧ FourEulerHom q (g d)) ∧
      ∀ a, fourCGSpecialize a Q = ∑ d ∈ Q.support, ((l d).map a).prod • g d := by
  classical
  choose l g spec using fun d => fourCGMonomial d (Q.coeff d)
  refine ⟨l,g,?_,?_⟩
  · intro d hd
    have hl : leftDeg d = j := funext fun i => h d hd (.inl i)
    have hr : rightDeg d = q := funext fun i => h d hd (.inr i)
    exact ⟨(spec d).1.trans hl,hr ▸ (spec d).2.1⟩
  · intro a
    conv_lhs => rw [Q.as_sum,map_sum]
    exact Finset.sum_congr rfl fun d _ => (spec d).2.2 a

#print axioms fourCGInverse
end
end Q484.Crystal
