import Q484.SignedFull.DirectPsiChart

namespace Q484.Signed.Direct
open Q484.Height.MarkedProjection

def psiAxisEquiv (I : Type) : (I ⊕ (Bool × Fin 2)) ≃ PsiAxis I where
  toFun
    | .inl i => .inl i
    | .inr (true,j) => .inr (.inl j)
    | .inr (false,j) => .inr (.inr j)
  invFun
    | .inl i => .inl i
    | .inr (.inl j) => .inr (true,j)
    | .inr (.inr j) => .inr (false,j)
  left_inv := by rintro (i | ⟨b,j⟩); · rfl
                 cases b <;> rfl
  right_inv := by rintro (i | (j | j)) <;> rfl

def psiSigmaReindex {I : Type} (J₀ : I ⊕ (Bool × Fin 2) → Type) :
    Sigma J₀ ≃ Sigma (J₀ ∘ (psiAxisEquiv I).symm) where
  toFun
    | ⟨.inl i,x⟩ => ⟨.inl i,x⟩
    | ⟨.inr (true,j),x⟩ => ⟨.inr (.inl j),x⟩
    | ⟨.inr (false,j),x⟩ => ⟨.inr (.inr j),x⟩
  invFun := fun p => ⟨(psiAxisEquiv I).symm p.1,p.2⟩
  left_inv := by
    rintro ⟨i | ⟨b,j⟩,x⟩
    · rfl
    · cases b <;> rfl
  right_inv := by rintro ⟨i | (j | j),x⟩ <;> rfl

def psiPReindex {I : Type} (J₀ : I ⊕ (Bool × Fin 2) → Type) :
    (Unit × P J₀) ≃ (Unit × P (J₀ ∘ (psiAxisEquiv I).symm)) :=
  Equiv.prodCongr (Equiv.refl Unit) (Equiv.optionCongr
    (Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumCongr
      (Equiv.prodCongr (psiAxisEquiv I) (Equiv.refl (Fin 3)))
      (Equiv.prodCongr (psiSigmaReindex J₀) (Equiv.refl (Fin 3))))))

open MvPolynomial
variable {I K F : Type} [CommSemiring K] [CommSemiring F]

theorem psiPReindex_eval₂ (J₀ : I ⊕ (Bool × Fin 2) → Type) (φ : K →+* F)
    (x : Unit × P (J₀ ∘ (psiAxisEquiv I).symm) → F) (p : MvPolynomial (Unit × P J₀) K) :
    eval₂ φ x (rename (psiPReindex J₀) p) = eval₂ φ (x ∘ psiPReindex J₀) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [map_add, eval₂_add, ha, hb]
  | mul_X a i ha => simp only [map_mul, rename_X, eval₂_mul, ha, eval₂_X, Function.comp_apply]

theorem psiPReindex_eval₂_symm (J₀ : I ⊕ (Bool × Fin 2) → Type) (φ : K →+* F)
    (x : Unit × P J₀ → F) (p : MvPolynomial (Unit × P J₀) K) :
    eval₂ φ (x ∘ (psiPReindex J₀).symm) (rename (psiPReindex J₀) p) = eval₂ φ x p := by
  rw [psiPReindex_eval₂, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

#print axioms psiPReindex
#print axioms psiPReindex_eval₂_symm
end Q484.Signed.Direct
