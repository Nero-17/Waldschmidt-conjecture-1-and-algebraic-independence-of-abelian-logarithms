import Q484.Crystal.ExceptionNeroPolarExpand

namespace Q484.Crystal
open Polynomial
open scoped Classical

def neroPolarAtoms (I : Type) [Fintype I] : Set ((I → NeroSL ℂ) → ℂ) :=
  {f | ∃ (ℓ : I → (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (t k : I → ℕ),
    (∀ i, Even (t i)) ∧ (∀ i, k i ≤ t i) ∧
    f = fun g => ∏ i, ((C (ℓ i (fun r => (g i).val r 0)) +
      C (ℓ i (fun r => (g i).val r 1)) * X)^(t i)).coeff (k i)}

theorem exceptionNeroPolarExtract {I : Type} [Fintype I]
    (F : (I → NeroSL ℂ) → ℂ) (hF : F ∈ Submodule.span ℂ (neroPolarAtoms I)) :
    ∃ (Ω : Type) (_ : Fintype Ω) (ℓ : Ω → I → (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
      (c : Ω → ℂ) (d : I → ℕ) (t k : Ω → I → ℕ),
      (∀ ω i, t ω i ≤ d i) ∧ (∀ ω i, Even (t ω i)) ∧ (∀ ω i, k ω i ≤ t ω i) ∧
      ∀ g, F g = neroPolarFunction t k ℓ c g := by
  obtain ⟨n,c,Y,hy⟩ := Submodule.mem_span_set'.mp hF
  have mem : ∀ j, (Y j).val ∈ neroPolarAtoms I := fun j => (Y j).property
  simp only [neroPolarAtoms, Set.mem_setOf_eq] at mem
  choose ℓ t k et hk eq using mem
  refine ⟨Fin n,inferInstance,ℓ,c,fun i => Finset.univ.sup (fun j => t j i),
    t,k,fun j i => Finset.le_sup (f := fun z => t z i) (Finset.mem_univ j),et,hk,?_⟩
  intro g
  rw [← hy]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eq, neroPolarFunction]

#print axioms exceptionNeroPolarExtract
end Q484.Crystal
