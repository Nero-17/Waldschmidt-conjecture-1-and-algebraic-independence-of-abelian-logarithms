import Q484.Crystal.ExceptionNeroColumnEntry
import Q484.Crystal.ExceptionNeroMultiplierMerge
namespace Q484.Crystal
open Polynomial
variable {K I Ω : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype Ω]

/-- The arbitrary finite expansion of F uses one index for each polarized
summand, allowing both the multidegree and the original column to vary. -/
noncomputable def neroPolarFunction (t k : Ω → I → ℕ)
    (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K) (g : I → NeroSL K) : K :=
  ∑ ω, c ω * ∏ i, ((C (ℓ ω i (fun r => (g i).val r 0)) +
    C (ℓ ω i (fun r => (g i).val r 1)) * X)^(t ω i)).coeff (k ω i)

noncomputable def neroPolarTerm (t : Ω → I → ℕ)
    (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K)
    (a : Σ ω, ∀ i, Fin (t ω i + 1)) (g : I → NeroSL K) : K :=
  c a.1 * ∏ i, ((t a.1 i).choose (a.2 i).val : K) *
    ℓ a.1 i (fun r => (g i).val r 0)^(t a.1 i-(a.2 i).val) *
    ℓ a.1 i (fun r => (g i).val r 1)^(a.2 i).val

theorem exceptionNeroPolarExpand (t k : Ω → I → ℕ)
    (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K) (M : I → NeroSL K) :
    neroRightTranslate M (neroPolarFunction t k ℓ c) =
      ∑ a : Σ ω, ∀ i, Fin (t ω i + 1),
        (∏ i, fourPeterEntry (M i).val (t a.1 i) (a.2 i).val (k a.1 i)) •
          neroPolarTerm t ℓ c a := by
  funext g
  rw [Finset.sum_apply,Fintype.sum_sigma]
  unfold neroRightTranslate neroPolarFunction
  apply Finset.sum_congr rfl
  intro ω _
  simp only [exceptionNeroColumnEntry]
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,neroPolarTerm,Finset.prod_mul_distrib]
  ring

#print axioms exceptionNeroPolarExpand
end Q484.Crystal
