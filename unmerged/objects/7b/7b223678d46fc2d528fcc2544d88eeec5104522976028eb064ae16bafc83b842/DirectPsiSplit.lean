import Q484.HeightFull.ChosenGeneratorField

namespace Q484.Signed.Direct
open Q484.HeightGrid MvPolynomial
noncomputable section

abbrev PsiMoving (I J : Type) := ((I ⊕ Fin 2) × Fin 3) ⊕ Unit ⊕ (J × Bool)

def psiSplitEquiv (I J : Type) : PsiMoving I J ⊕ (Fin 2 × Fin 3) ≃ ChosenGenerator I J where
  toFun
    | .inl (.inl (.inl i,k)) => .inr (.inl (.inl i,k+1))
    | .inl (.inl (.inr j,k)) => .inr (.inl (.inr (.inl j),k+1))
    | .inl (.inr (.inl u)) => .inl u
    | .inl (.inr (.inr z)) => .inr (.inr z)
    | .inr (j,k) => .inr (.inl (.inr (.inr j),k+1))
  invFun
    | .inl u => .inl (.inr (.inl u))
    | .inr (.inl (.inl i,k)) => .inl (.inl (.inl i,k-1))
    | .inr (.inl (.inr (.inl j),k)) => .inl (.inl (.inr j,k-1))
    | .inr (.inl (.inr (.inr j),k)) => .inr (j,k-1)
    | .inr (.inr z) => .inl (.inr (.inr z))
  left_inv := by
    rintro ((⟨i|j,k⟩|u|z)|⟨j,k⟩) <;> simp
  right_inv := by
    rintro (u|⟨i|j|j,k⟩|z) <;> simp

variable {I J F K : Type} [Field F] [CommSemiring K]

def psiFixedIndex (m : ChosenGenerator I J →₀ ℕ) : (Fin 2 × Fin 3) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => m (psiSplitEquiv I J (.inr i)))

def psiFixedPoly (F : Type) [Field F] (m : ChosenGenerator I J →₀ ℕ) :
    MvPolynomial (Fin 2 × Fin 3) F :=
  monomial (psiFixedIndex m) (1 : F)

variable [Fintype I] [Fintype J]

def psiMovingIndex (m : ChosenGenerator I J →₀ ℕ) : PsiMoving I J →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => m (psiSplitEquiv I J (.inl i)))

def psiMovingPoly (q : MvPolynomial (ChosenGenerator I J) F) (m : ChosenGenerator I J →₀ ℕ) :
    MvPolynomial (PsiMoving I J) F :=
  monomial (psiMovingIndex m) (q.coeff m)

theorem psiSplit_eval (φ : F →+* K) (x : ChosenGenerator I J → K)
    (q : MvPolynomial (ChosenGenerator I J) F) :
    eval₂Hom φ x q =
      ∑ m ∈ q.support,
        eval₂Hom φ (fun i => x (psiSplitEquiv I J (.inl i))) (psiMovingPoly q m) *
        eval₂Hom φ (fun i => x (psiSplitEquiv I J (.inr i))) (psiFixedPoly F m) := by
  classical
  conv_lhs => rw [q.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold psiMovingPoly psiFixedPoly
  rw [eval₂Hom_monomial, eval₂Hom_monomial, eval₂Hom_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp), ← Equiv.prod_comp (psiSplitEquiv I J),
    Fintype.prod_sum_type, mul_assoc]
  rfl

#print axioms psiSplit_eval
end
end Q484.Signed.Direct
