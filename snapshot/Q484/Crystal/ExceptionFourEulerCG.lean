import Q484.Crystal.ExceptionFourEulerMax

namespace Q484.Crystal
variable {I K : Type} [Field K] [CharZero K] [DecidableEq I] [Fintype I]

def FourEulerCG (t M l j : I → ℕ) : Prop :=
  ∀ i, ∃ m : ℕ, m ≤ M i ∧ m % 2 = M i % 2 ∧
    j i ≤ t i ∧ j i ≤ m ∧ t i + m = l i + 2 * j i

theorem fourEulerCG_iff {t M l j : I → ℕ}
    (parity : ∀ i, (t i + M i) % 2 = l i % 2) :
    FourEulerCG t M l j ↔ FourEulerAllowed t M l j := by
  constructor
  · intro h i
    obtain ⟨m,hm,_,ht,hj,eq⟩ := h i
    exact ⟨ht,m-j i,by omega,by omega⟩
  · intro h i
    obtain ⟨ht,q,eq,hq⟩ := h i
    have hp := parity i
    exact ⟨j i+q,hq,by omega,ht,by omega,by omega⟩

theorem fourEulerCGNormalize {t M l : I → ℕ}
    (L : Set (MvPolynomial (I × Fin 2) K))
    (baseHom : ∀ f ∈ L, FourEulerHom t f)
    (parity : ∀ i, (t i + M i) % 2 = l i % 2)
    (lower : ∀ i, t i ≤ l i + M i)
    (upper : ∀ i, l i ≤ t i + M i) :
    (⨆ j : {j // FourEulerCG t M l j}, fourEulerSpan L t l j.val) =
      fourEulerSpan L t l (fourEulerMax t M l) := by
  have feasible : FourEulerAllowed t M l (fun i => t i - l i) := by
    intro i
    have low := lower i
    have high := upper i
    change t i - l i ≤ t i ∧ ∃ q : ℕ,
      t i + q = l i + (t i - l i) ∧ t i - l i + q ≤ M i
    exact ⟨Nat.sub_le _ _, l i - t i, by omega, by omega⟩
  apply le_antisymm
  · refine iSup_le fun j => fourEulerSpanMono baseHom (fun i => min_le_left _ _)
      (fourEulerMaxSpec ((fourEulerCG_iff parity).mp j.property)).1
  · exact le_iSup (fun j : {j // FourEulerCG t M l j} => fourEulerSpan L t l j.val)
      ⟨_, (fourEulerCG_iff parity).mpr (fourEulerMaxSpec feasible).2⟩

#print axioms fourEulerCG_iff
#print axioms fourEulerCGNormalize
end Q484.Crystal
