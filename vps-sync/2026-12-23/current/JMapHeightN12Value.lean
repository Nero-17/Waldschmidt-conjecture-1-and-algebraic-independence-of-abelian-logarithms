import Q484.Stopping.Detect
import Mathlib.Data.Complex.Basic
namespace Q484.OneEquation
open MvPolynomial

theorem n12_integral_value {ι F : Type*} [Finite ι] [Field F] [CharZero F]
    (f : MvPolynomial ι F) (hf : f ≠ 0) :
    ∃ a : ι → ℤ, eval (fun i => (a i : F)) f ≠ 0 ∧
      ∀ σ : F →+* ℂ, eval₂Hom σ (σ ∘ (fun i => (a i : F))) f ≠ 0 := by
  classical
  obtain ⟨s,_,htest⟩ := Q484.Stopping.finite_integral_tests
    (1 : MvPolynomial ι F) one_ne_zero f.totalDegree
  have hex : ∃ a ∈ s, eval (fun i => (a i : F)) f ≠ 0 := by
    by_contra! h
    exact hf (htest f le_rfl h)
  obtain ⟨a,_,ha⟩ := hex
  refine ⟨a,ha,?_⟩
  intro σ
  have he (g : MvPolynomial ι F) :
      σ (eval (fun i => (a i : F)) g) =
        eval₂Hom σ (σ ∘ (fun i => (a i : F))) g := by
    induction g using MvPolynomial.induction_on with
    | C c => simp
    | add g h hg hh => simp only [map_add, hg, hh]
    | mul_X g i hg => simp only [map_mul, eval_X, eval₂Hom_X', hg, Function.comp_apply]
  rw [← he]
  exact fun hz => ha (σ.injective (hz.trans (map_zero σ).symm))
end Q484.OneEquation
