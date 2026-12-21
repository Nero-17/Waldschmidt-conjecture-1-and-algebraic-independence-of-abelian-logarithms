import Q484.SignedFull.DirectRegManyTransport

namespace Q484.Signed.Direct
open Q484.Crystal Matrix MvPolynomial
variable {I J S V F : Type} [Field F]
    (B : S → Matrix (Fin 2) (Fin 2) (MvPolynomial V F)) (curve : I → S) (n : ℕ)
    (l : I → Fin 2 → MvPolynomial V F) (g : J → MvPolynomial V F)
    (row col : J → I) (χ q : I → MvPolynomial V F)
    (x : Col I J → MvPolynomial V F) (u : S)
    (hB : ∀ s i j, (B s i j).totalDegree ≤ 1)
    (hl : ∀ i j, (l i j).totalDegree ≤ 1) (hg : ∀ j, (g j).totalDegree ≤ 2)
    (hχ : ∀ i, (χ i).totalDegree ≤ 1) (hq : ∀ i, (q i).totalDegree ≤ 1)
    (hx : ∀ j, (x j).totalDegree ≤ 0)

include hB hl hg hχ hq hx
theorem transportedJet_degree (j : Col I J) :
    (transportedJet B curve n l g row col χ q x u j).totalDegree ≤ 2 := by
  have hn : ((n : MvPolynomial V F) * x .scalar).totalDegree ≤ 0 := by
    refine (totalDegree_mul _ _).trans ?_
    rw [← map_natCast (C : F →+* MvPolynomial V F) n, totalDegree_C, zero_add]
    exact hx _
  cases j with
  | scalar => exact (hx .scalar).trans (by decide)
  | fixed a b => exact (hx (.fixed a b)).trans (by decide)
  | moving a b =>
    simp only [transportedJet, Matrix.mulVec, dotProduct]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add (hB u a i) (hx _)).trans (by decide))
  | log i a =>
    simp only [transportedJet, Matrix.mulVec, dotProduct]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b _ => ?_)
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (hB _ _ _)
      ((totalDegree_sub _ _).trans (max_le ((hx _).trans (by decide : 0 ≤ 1))
        ((totalDegree_mul _ _).trans (Nat.add_le_add hn (hl i b))))))
  | center t =>
    rw [transportedJet]
    refine (totalDegree_sub _ _).trans (max_le ?_ ((totalDegree_mul _ _).trans
      (Nat.add_le_add hn (hg t))))
    refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_mul _ _).trans
      ((Nat.add_le_add (hq _) (hx _)).trans (by decide))))
    exact (totalDegree_sub _ _).trans (max_le ((hx _).trans (by decide))
      ((totalDegree_mul _ _).trans ((Nat.add_le_add (hχ _) (hx _)).trans (by decide))))

theorem transportedJet_aeval_degree (P : MvPolynomial (Col I J) F) :
    (aeval (transportedJet B curve n l g row col χ q x u) P).totalDegree ≤ P.totalDegree * 2 := by
  classical
  let Z := transportedJet B curve n l g row col χ q x u
  have hZ := transportedJet_degree B curve n l g row col χ q x u hB hl hg hχ hq hx
  conv_lhs => rw [P.as_sum,map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro d hd
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  change (C (P.coeff d) : MvPolynomial V F).totalDegree +
    (∏ i ∈ d.support, Z i ^ d i).totalDegree ≤ _
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have h := Nat.mul_le_mul_right 2 (show (∑ i ∈ d.support, d i) ≤ P.totalDegree from le_totalDegree hd)
  rw [Finset.sum_mul] at h
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
  exact (totalDegree_pow _ _).trans (by simpa [Z,Nat.mul_comm] using Nat.mul_le_mul_left (d i) (hZ i))

#print axioms transportedJet_degree
#print axioms transportedJet_aeval_degree
end Q484.Signed.Direct
