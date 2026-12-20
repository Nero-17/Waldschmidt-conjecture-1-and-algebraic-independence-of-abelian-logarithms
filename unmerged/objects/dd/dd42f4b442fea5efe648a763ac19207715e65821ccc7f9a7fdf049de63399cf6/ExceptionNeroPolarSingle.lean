import Q484.Crystal.ExceptionNeroPolarErase
import Q484.Crystal.ExceptionNeroPolarDiag
import Q484.Crystal.ExceptionNeroBinary

namespace Q484.Crystal
open Polynomial

def neroPolarSingles (K : Type) [Field K] (d : ℕ) : Set (NeroSL K → K) :=
  {f | ∃ (t k : ℕ) (ℓ : (Fin 2 → K) →ₗ[K] K), t ≤ d ∧ Even t ∧ k ≤ t ∧
    f = fun g => ((C (ℓ (fun r => g.val r 0)) + C (ℓ (fun r => g.val r 1)) * X)^t).coeff k}

private theorem neroPolarEraseCard {J : Type} [Fintype J] [DecidableEq J]
    (i j : J) (hij : i ≠ j) :
    Fintype.card {k : J // k ≠ i ∧ k ≠ j} + 2 = Fintype.card J := by
  have h (k : J) :
      (if k ≠ i ∧ k ≠ j then 1 else 0) + (if k = i then 1 else 0) +
        (if k = j then 1 else 0) = (1 : ℕ) := by
    by_cases hi : k = i
    · subst k; simp [hij]
    by_cases hj : k = j <;> simp [hi,hj,Ne.symm hij]
  have e := congrArg (fun f : J → ℕ => ∑ k, f k) (funext h)

  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at e
  simpa [Fintype.card_subtype, Finset.sum_boole, Nat.add_assoc] using e

theorem exceptionNeroPolarSingle {K J : Type} [Field K] [CharZero K] [Fintype J] [DecidableEq J]
    (d : ℕ) (hd : Fintype.card J ≤ d) (he : Even (Fintype.card J)) (α β : J → Fin 2) :
    (fun g : NeroSL K => ∏ l, g.val (α l) (β l)) ∈ Submodule.span K (neroPolarSingles K d) := by
  let S := Submodule.span K (neroPolarSingles K d)
  suffices aux : ∀ n : ℕ, ∀ (T : Type) [Fintype T] [DecidableEq T], Fintype.card T = n →
      n ≤ d → Even n → ∀ a b : T → Fin 2,
        (fun g : NeroSL K => ∏ l, g.val (a l) (b l)) ∈ S from aux _ J rfl hd he α β
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T _ _ hn hnd hen a b
    let x := fun (u : T → Fin 2) (g : NeroSL K) => ∏ l, g.val (u l) (b l)
    refine exceptionNeroReverse S x (exceptionNeroPairSwap S x ?_) ?_ a
    · intro i j hij p
      obtain ⟨c,eq⟩ := exceptionNeroPolarErase (K:=K) b i j hij p
      unfold x
      rw [eq]
      apply S.smul_mem
      have sz := neroPolarEraseCard i j hij
      rw [hn] at sz
      refine ih _ (show Fintype.card {k : T // k ≠ i ∧ k ≠ j} < n by omega)
        _ rfl (by omega) ?_ p (fun l => b l.val)
      obtain ⟨u,hu⟩ := hen
      exact ⟨u-1,by omega⟩
    · intro z
      obtain ⟨k,ℓ,c,hk,eq⟩ := exceptionNeroPolarDiag b z
      unfold x
      rw [eq]
      exact S.smul_mem c (Submodule.subset_span
        ⟨Fintype.card T,k,ℓ,hn.le.trans hnd,hn.symm ▸ hen,hk,rfl⟩)

#print axioms exceptionNeroPolarSingle
end Q484.Crystal

