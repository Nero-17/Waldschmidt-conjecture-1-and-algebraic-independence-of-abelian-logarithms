import Q484.Crystal.ExceptionNeroPolarMerge
import Q484.Crystal.ExceptionNeroWordCount

namespace Q484.Crystal
variable {K I Ω : Type} [Field K] [Fintype I] [DecidableEq I]

def neroPolarWordWeight {d : I → ℕ} (β : ∀ i, Fin (d i) → Fin 2) (i : I) : ℕ :=
  (Finset.univ.filter (fun j => β i j = 1)).card

theorem exceptionNeroPolarWordBound {d : I → ℕ} (β : ∀ i, Fin (d i) → Fin 2) (i : I) :
    neroPolarWordWeight β i ≤ d i := by
  unfold neroPolarWordWeight
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

def neroPolarWordLabel (n d k₀ : I → ℕ) (hd : ∀ i, d i ≤ n i)
    (hk₀ : ∀ i, k₀ i ≤ d i) (β : ∀ i, Fin (d i) → Fin 2) (i : I) :
    NeroPeterIndex (n i) :=
  ⟨⟨d i,Nat.lt_succ_of_le (hd i)⟩,
    ⟨neroPolarWordWeight β i,Nat.lt_succ_of_le (exceptionNeroPolarWordBound β i)⟩,
    ⟨k₀ i,Nat.lt_succ_of_le (hk₀ i)⟩⟩

open Classical in
theorem exceptionNeroPolarCount (n : I → ℕ) (t k : Ω → I → ℕ)
    (ht : ∀ ω i, t ω i ≤ n i) (hk : ∀ ω i, k ω i ≤ t ω i)
    (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K)
    (d k₀ : I → ℕ) (hd : ∀ i, d i ≤ n i) (hk₀ : ∀ i, k₀ i ≤ d i)
    (β : ∀ i, Fin (d i) → Fin 2) (ω : Ω) (et : t ω = d) (ek : k ω = k₀) :
    (∑ j : ∀ i, Fin (t ω i+1),
      if neroPolarLabel n t k ht hk ⟨ω,j⟩ = neroPolarWordLabel n d k₀ hd hk₀ β
      then neroPolarTerm t ℓ c ⟨ω,j⟩ else 0) =
    (∏ i, ((d i).choose (neroPolarWordWeight β i) : K)) •
      (fun g : I → NeroSL K => c ω * ∏ i, ∏ j, ℓ ω i (fun r => (g i).val r (β i j))) := by
  subst d
  subst k₀
  let b : ∀ i, Fin (t ω i+1) := fun i =>
    ⟨neroPolarWordWeight β i,Nat.lt_succ_of_le (exceptionNeroPolarWordBound β i)⟩
  have he : neroPolarLabel n t k ht hk ⟨ω,b⟩ =
      neroPolarWordLabel n (t ω) (k ω) hd hk₀ β := rfl
  rw [Finset.sum_eq_single b]
  · rw [if_pos he]
    funext g
    simp only [neroPolarTerm,Pi.smul_apply,smul_eq_mul,exceptionNeroWordCount,b,
      neroPolarWordWeight,Finset.prod_mul_distrib]
    ring
  · intro j _ hj
    apply if_neg
    intro eq
    apply hj
    funext i
    apply Fin.ext
    exact congrArg (fun a : NeroPeterIndex (n i) => a.2.1.val) (congrFun eq i)
  · simp

#print axioms exceptionNeroPolarCount
end Q484.Crystal
