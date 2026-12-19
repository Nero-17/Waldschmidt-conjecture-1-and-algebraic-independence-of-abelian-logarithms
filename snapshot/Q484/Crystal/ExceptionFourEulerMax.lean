import Q484.Crystal.ExceptionFourEulerSpan

namespace Q484.Crystal
open MvPolynomial
variable {I K : Type} [Field K] [CharZero K] [DecidableEq I] [Fintype I]

def fourEulerMax (t M l : I → ℕ) : I → ℕ :=
  fun i => min (t i) ((t i + M i - l i) / 2)

def FourEulerAllowed (t M l j : I → ℕ) : Prop :=
  ∀ i, j i ≤ t i ∧ ∃ q : ℕ, t i + q = l i + j i ∧ j i + q ≤ M i

theorem fourEulerMaxSpec {t M l j : I → ℕ} (h : FourEulerAllowed t M l j) :
    j ≤ fourEulerMax t M l ∧ FourEulerAllowed t M l (fourEulerMax t M l) := by
  constructor
  · intro i
    obtain ⟨le,q,eq,lim⟩ := h i
    change j i ≤ min (t i) ((t i + M i - l i) / 2)
    refine le_min le ?_
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
  · intro i
    obtain ⟨le,q,eq,lim⟩ := h i
    refine ⟨min_le_left _ _, l i + fourEulerMax t M l i - t i, ?_, ?_⟩ <;>
      unfold fourEulerMax <;> omega

theorem fourEulerMaxNormalize {t M l : I → ℕ}
    (L : Set (MvPolynomial (I × Fin 2) K))
    (baseHom : ∀ f ∈ L, FourEulerHom t f)
    (feasible : ∃ j, FourEulerAllowed t M l j) :
    (⨆ j : {j // FourEulerAllowed t M l j}, fourEulerSpan L t l j.val) =
      fourEulerSpan L t l (fourEulerMax t M l) := by
  obtain ⟨a, ha⟩ := feasible
  apply le_antisymm
  · refine iSup_le fun j => fourEulerSpanMono baseHom (fun i => min_le_left _ _)
      (fourEulerMaxSpec j.property).1
  · exact le_iSup (fun j : {j // FourEulerAllowed t M l j} => fourEulerSpan L t l j.val)
      ⟨_, (fourEulerMaxSpec ha).2⟩

#print axioms fourEulerMaxSpec
#print axioms fourEulerMaxNormalize
end Q484.Crystal
