import Q484.Crystal.ExceptionFourEuler

namespace Q484.Crystal
open MvPolynomial
noncomputable section
variable {I K : Type} [Field K] [DecidableEq I]
local notation "P" => MvPolynomial (I × Fin 2) K

inductive FourEulerJet (L : Set P) : (I → ℕ) → P → Prop where
  | base {p : P} : p ∈ L → FourEulerJet L 0 p
  | step {j : I → ℕ} {p : P} (i : I) (b : Fin 2) :
      FourEulerJet L j p → FourEulerJet L (fourEulerUp j i) (pderiv (i,b) p)

variable {L : Set (MvPolynomial (I × Fin 2) K)} {t j J q l : I → ℕ}
  {p g : MvPolynomial (I × Fin 2) K}

theorem FourEulerJet.hom (h : FourEulerJet (K := K) (I := I) L j p)
    (baseHom : ∀ f : P, f ∈ L → FourEulerHom t f) (le : j ≤ t) :
    FourEulerHom (t - j) p := by
  induction h with
  | base hp => simpa using baseHom _ hp
  | @step j p i b hj ih =>
    have sub : j ≤ t := fun k => le_trans (Nat.le_add_right _ _) (le k)
    have eq : t - j = fourEulerUp (t - fourEulerUp j i) i := by
      funext k
      have hk := le k
      simp only [Pi.sub_apply,fourEulerUp] at hk ⊢
      omega
    have hp := ih sub
    rw [eq] at hp
    exact FourEulerHom.partial i b hp

def fourEulerSpan (L : Set P) (t l j : I → ℕ) : Submodule K P :=
  Submodule.span K {z | ∃ (p g : P) (q : I → ℕ), FourEulerJet L j p ∧
    FourEulerHom q g ∧ (∀ k, t k + q k = l k + j k) ∧ z = p * g}

variable [CharZero K]

theorem fourEulerSpanStep (baseHom : ∀ f : P, f ∈ L → FourEulerHom t f)
    (le : j ≤ t) (i : I) (lt : j i < t i) :
    fourEulerSpan L t l j ≤ fourEulerSpan L t l (fourEulerUp j i) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p,g,q,hp,hg,eq,rfl⟩
  let S := fourEulerSpan L t l (fourEulerUp j i)
  have mem (b : Fin 2) : pderiv (i,b) p * (X (i,b) * g) ∈ S := by
    apply Submodule.subset_span
    refine ⟨_,_,_,FourEulerJet.step i b hp, hg.mulX i b, ?_, rfl⟩
    intro k
    simp only [fourEulerUp]
    have := eq k
    omega
  have e := (hp.hom baseHom le).euler i
  have h : (((t - j) i : ℕ) : K) • (p * g) ∈ S := by
    rw [← smul_mul_assoc, ← e, add_mul]
    have h' (b : Fin 2) : X (i,b) * pderiv (i,b) p * g ∈ S := by
      rw [mul_comm (X (i,b)), mul_assoc]
      exact mem b
    exact S.add_mem (h' 0) (h' 1)
  have nz : (((t - j) i : ℕ) : K) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt lt)
  change p * g ∈ S
  simpa only [inv_smul_smul₀ nz] using S.smul_mem ((((t - j) i : ℕ) : K)⁻¹) h

variable [Fintype I]

theorem fourEulerSpanMono (baseHom : ∀ f : P, f ∈ L → FourEulerHom t f)
    (bound : J ≤ t) (le : j ≤ J) :
    fourEulerSpan L t l j ≤ fourEulerSpan L t l J := by
  classical
  suffices ∀ n : ℕ, ∀ a : I → ℕ, a ≤ J → (∑ k, (J k - a k)) ≤ n →
      fourEulerSpan L t l a ≤ fourEulerSpan L t l J by
    exact this _ j le le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a ha mass
    by_cases same : a = J
    · rw [same]
    obtain ⟨i,hi⟩ : ∃ i, a i < J i := by
      by_contra! h
      exact same (le_antisymm ha h)
    have up : fourEulerUp a i ≤ J := by
      intro k
      by_cases hk : k = i
      · subst k; simpa [fourEulerUp] using hi
      · simpa [fourEulerUp,hk] using ha k
    have dec : (∑ k, (J k - fourEulerUp a i k)) < ∑ k, (J k - a k) := by
      apply Finset.sum_lt_sum
      · intro k _
        exact Nat.sub_le_sub_left (Nat.le_add_right _ _) _
      · refine ⟨i, Finset.mem_univ _, ?_⟩
        simp only [fourEulerUp, if_true]
        omega
    exact (fourEulerSpanStep baseHom (ha.trans bound) i (hi.trans_le (bound i))).trans
      (ih _ (dec.trans_le mass) _ up le_rfl)

#print axioms FourEulerJet.hom
#print axioms fourEulerSpanStep
#print axioms fourEulerSpanMono
end
end Q484.Crystal

