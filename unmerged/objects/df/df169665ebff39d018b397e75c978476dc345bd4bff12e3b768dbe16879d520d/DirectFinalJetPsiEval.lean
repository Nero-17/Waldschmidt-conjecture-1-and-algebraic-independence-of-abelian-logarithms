import Mathlib

namespace Q484.Signed.Direct
open MvPolynomial
noncomputable section
variable {V X J F K : Type} [CommSemiring F] [CommSemiring K]

def finalJetPsiMark [Fintype V] (m : (V ⊕ X ⊕ Unit ⊕ (J × Bool)) →₀ ℕ) : V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun v => m (.inl v))

def finalJetPsiEll [Fintype X] (m : (V ⊕ X ⊕ Unit ⊕ (J × Bool)) →₀ ℕ) : X →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun v => m (.inr (.inl v)))

def finalJetPsiScalar (m : (V ⊕ X ⊕ Unit ⊕ (J × Bool)) →₀ ℕ) : ℕ :=
  m (.inr (.inr (.inl ())))

def finalJetPsiWeight (m : (V ⊕ X ⊕ Unit ⊕ (J × Bool)) →₀ ℕ) (j : J) : ℤ :=
  (m (.inr (.inr (.inr (j,true)))) : ℤ) - m (.inr (.inr (.inr (j,false))))

def finalJetPsiEval (φ : F →+* K) (marks : V → K) (T : X → K) (x : K) (Z : J → Kˣ)
    (P : MvPolynomial (V ⊕ X ⊕ Unit ⊕ (J × Bool)) F) : K :=
  eval₂Hom φ (Sum.elim marks (Sum.elim T (Sum.elim (fun _ => x)
    (fun p => if p.2 then (Z p.1 : K) else (↑(Z p.1)⁻¹ : K))))) P

variable [Fintype V] [Fintype X] [Fintype J]

theorem finalJetPsiEval_eq_sum (φ : F →+* K) (marks : V → K) (T : X → K) (x : K) (Z : J → Kˣ)
    (P : MvPolynomial (V ⊕ X ⊕ Unit ⊕ (J × Bool)) F) :
    finalJetPsiEval φ marks T x Z P =
      ∑ m ∈ P.support, eval₂Hom φ marks (monomial (finalJetPsiMark m) 1) *
        eval₂Hom φ T (monomial (finalJetPsiEll m) (P.coeff m)) * x ^ finalJetPsiScalar m *
        ∏ j, (↑(Z j ^ finalJetPsiWeight m j) : K) := by
  classical
  unfold finalJetPsiEval
  conv_lhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval₂Hom_monomial, eval₂Hom_monomial, eval₂Hom_monomial,
    Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type, Fintype.prod_sum_type,
    Fintype.prod_sum_type, Fintype.prod_prod_type]
  have mark (v : V) : finalJetPsiMark m v = m (.inl v) :=
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun w : V => m (.inl w))) v
  have ell (v : X) : finalJetPsiEll m v = m (.inr (.inl v)) :=
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun w : X => m (.inr (.inl w)))) v
  simp [Fintype.prod_bool, mark, ell, finalJetPsiScalar, finalJetPsiWeight,
    sub_eq_add_neg, zpow_add, zpow_neg, ← inv_pow]
  <;> ring

#print axioms finalJetPsiEval_eq_sum
end
end Q484.Signed.Direct
