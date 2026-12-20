import Q484.SignedFull.DirectFinalJetMatrix
import Q484.SignedFull.DirectShiftedFrame
import Q484.Criterion.JetCoefficients
import Q484.Criterion.FiniteAnchor

namespace Q484.Signed.Direct
open Q484.JointCrystal Q484.Crystal Q484.CrystalFull Q484.Criterion MvPolynomial
noncomputable section
variable {I J S : Type} {L : ℕ}

def finalJetNode (a : FinalParam I J S → Fin L) : FinalParam I J S → ℂ :=
  manyEntries (fun i => gridNode ℂ (a (.inl i))) (shiftedFrame (fun j => a (.inr j)))

variable [Finite (FinalParam I J S)]

theorem finalJetNode_zero (P : MvPolynomial (FinalParam I J S) ℂ)
    (hd : ∀ i, P.degreeOf i < L)
    (hz : ∀ a : FinalParam I J S → Fin L, eval (finalJetNode a) P = 0) : P = 0 := by
  classical
  let offset : FinalParam I J S → ℕ := Sum.elim (fun _ => 0)
    (fun j => if j.2.1 = j.2.2 then 2*L else 0)
  let node := fun i (n : Fin L) => ((n.val + offset i : ℕ) : ℂ)
  have inj (i) : Function.Injective (node i) := by
    intro x y h
    exact Fin.ext (Nat.add_right_cancel (Nat.cast_injective (R := ℂ) h))
  apply eq_zero_of_eval_zero_at_prod_finset P (fun i => Finset.univ.image (node i))
  · intro i
    rw [Finset.card_image_of_injective _ (inj i), Finset.card_univ, Fintype.card_fin]
    exact hd i
  · intro x hx
    have ex (i) : ∃ n, node i n = x i := by
      obtain ⟨n,_,he⟩ := Finset.mem_image.mp (hx i)
      exact ⟨n,he⟩
    choose a ha using ex
    have he : finalJetNode a = x := by
      funext i
      rw [← ha i]
      cases i with
      | inl i => simp [finalJetNode,manyEntries,node,offset,gridNode]
      | inr i => rfl
    rw [← he]
    exact hz a

theorem finalJetInterpolation (P Q : MvPolynomial (FinalParam I J S) ℂ)
    (hp : P.totalDegree < L) (hq : Q.totalDegree < L)
    (he : ∀ a : FinalParam I J S → Fin L, eval (finalJetNode a) P = eval (finalJetNode a) Q) :
    P = Q := by
  apply sub_eq_zero.mp
  refine finalJetNode_zero (L := L) _ (fun i => ?_) (fun a => ?_)
  · exact lt_of_le_of_lt (degreeOf_le_totalDegree _ _) (lt_of_le_of_lt (totalDegree_sub _ _) (max_lt hp hq))
  · rw [map_sub, he, sub_self]

#print axioms finalJetInterpolation
end
end Q484.Signed.Direct
