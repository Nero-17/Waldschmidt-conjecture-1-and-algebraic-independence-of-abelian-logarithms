import Q484.SignedFull.DirectFinalJetFrame
import Q484.SignedFull.DirectFinalJetCost

namespace Q484.Signed.Direct
open Q484.Crystal MvPolynomial
noncomputable section
variable {ι I J₀ C₀ F : Type} [Field F] [DecidableEq (Col I J₀)] {n : ℕ}
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)

def finalJetField (j : Fin n) :
    (ι × Fin 3) ⊕ FinalParam I J₀ C₀ → MvPolynomial ((ι × Fin 3) ⊕ FinalParam I J₀ C₀) F
  | .inr _ => 0
  | .inl (i,b) =>
    let V := fun a => rename (Sum.inr (α := ι × Fin 3))
      (finalJetMatrix F curve u₀ n₀ row col χ q₀ (finalEllipticRow (label i) a) (e j))
    if b = 0 then X (.inl (i,1)) * V 0
    else if b = 1 then (C (6:F) * X (.inl (i,0)) ^ 2 - C (c i)) * V 0
    else X (.inl (i,0)) * V 0 + V 1

theorem finalJetField_degree (hχ : ∀ i, (χ i).totalDegree ≤ 1)
    (hq : ∀ i, (q₀ i).totalDegree ≤ 1) (j : Fin n) (x : (ι × Fin 3) ⊕ FinalParam I J₀ C₀) :
    (finalJetField curve u₀ n₀ row col χ q₀ label e c j x).totalDegree ≤ 4 := by
  rcases x with ⟨i,b⟩ | x
  · have hv (a : Fin 2) :
        (rename (Sum.inr (α := ι × Fin 3))
          (finalJetMatrix F curve u₀ n₀ row col χ q₀ (finalEllipticRow (label i) a) (e j))).totalDegree ≤ 2 :=
      (totalDegree_rename_le _ _).trans (finalJetMatrix_degree curve u₀ n₀ row col χ q₀ hχ hq _ _)
    simp only [finalJetField]
    split
    · refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (hv 0))
      simp
    split
    · refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (hv 0))
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
      · rw [totalDegree_C,zero_add]
        exact (totalDegree_pow _ _).trans (by simp)
      · simp
    · refine (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans
        (Nat.add_le_add ?_ (hv 0))) ((hv 1).trans (by decide)))
      simp
  · simp [finalJetField]

#print axioms finalJetField_degree
end
end Q484.Signed.Direct
