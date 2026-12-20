import Q484.Unnumbered.SixSpan
import Q484.Unnumbered.SampleFull

namespace Q484.Tensor
open Q484.Stopping

variable {κ : Type} [Fintype κ] {n : ℕ}


theorem sepSixReduction [DecidableEq κ] {N : ℕ}
    (e : Option κ ≃ Fin 3 × Fin 3) (he : e none = (0,0))
    (a : Fin n → Option κ → ℤ) (T : AddSubgroup (Fin 3 × Fin 3 → ZMod N))
    (hT : ∀ X, sepInSpan a X → (fun i => (X (e.symm i) : ZMod N)) ∈ T)
    (hx : integralForm ℂ (Pi.single (none : Option κ) 1) ∈
      Submodule.span ℂ (Set.range fun i => integralForm ℂ (a i)))
    (hfive : ∀ t, integralForm ℂ (sampleFive e t) ∈
      Submodule.span ℂ (Set.range fun i => integralForm ℂ (a i))) :
    ∀ i j : Fin 3, (fun k : Fin 3 × Fin 3 => (symmetricEntry i j k.1 k.2 : ZMod N)) ∈ T := by
  have hcases : ∀ i j : Fin 3,
      (i = 0 ∧ j = 0) ∨ (∃ t, ∀ r s, symmetricEntry i j r s = symmetricFive t r s) := by
    decide
  intro i j
  rcases hcases i j with ⟨rfl,rfl⟩ | ⟨t,ht⟩
  · have h := hT _ (sepIntegralSpan a _ hx)
    convert h using 1
    funext k
    have hk : e.symm k = none ↔ k.1 = 0 ∧ k.2 = 0 := by
      rw [← e.injective.eq_iff,he,Equiv.apply_symm_apply,Prod.ext_iff]
    simp [Pi.single_apply,hk,symmetricEntry]
  · have h := hT _ (sepIntegralSpan a _ (hfive t))
    simpa only [sampleFive,Equiv.apply_symm_apply,ht] using h

theorem sepSixOutside [DecidableEq κ] {N : ℕ}
    (e : Option κ ≃ Fin 3 × Fin 3) (he : e none = (0,0))
    (a : Fin n → Option κ → ℤ) (T : AddSubgroup (Fin 3 × Fin 3 → ZMod N))
    (hT : ∀ X, sepInSpan a X → (fun i => (X (e.symm i) : ZMod N)) ∈ T)
    (hout : ¬ ∀ i j : Fin 3, (fun k : Fin 3 × Fin 3 =>
      (symmetricEntry i j k.1 k.2 : ZMod N)) ∈ T) :
    integralForm ℂ (Pi.single (none : Option κ) 1) ∉
      Submodule.span ℂ (Set.range fun i => integralForm ℂ (a i)) ∨
      ∃ t, integralForm ℂ (sampleFive e t) ∉
      Submodule.span ℂ (Set.range fun i => integralForm ℂ (a i)) := by
  by_contra! h
  exact hout (sepSixReduction e he a T hT h.1 h.2)

#print axioms sepSixOutside
end Q484.Tensor
