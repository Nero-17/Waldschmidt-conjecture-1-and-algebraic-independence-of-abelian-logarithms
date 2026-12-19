import Q484.SignedFull.DirectFinalJetField
import Q484.MixedFull.JetPolynomialCost

namespace Q484.Signed.Direct
open Q484.Crystal Q484.Mixed Q484.Local Q484.Readout Q484.PositiveSection MvPolynomial
noncomputable section
variable {ι I J₀ C₀ F : Type} [Field F] [DecidableEq (Col I J₀)] {n : ℕ}
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀]
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : ι × Fin 3 → F) (f : MvPolynomial (ι × Fin 3) F)

def finalJetPolynomial (k : Fin n → ℕ) : MvPolynomial (FinalParam I J₀ C₀) F :=
  aeval (Sum.elim (MvPolynomial.C ∘ z) MvPolynomial.X)
    (mixedJetPoly (finalJetField curve u₀ n₀ row col χ q₀ label e c)
      (fun _ : Unit => rename Sum.inl f) () k)

theorem finalJetSpecialize_degree {A B : Type} (x : A → F) (P : MvPolynomial (A ⊕ B) F) :
    (aeval (Sum.elim (C ∘ x) (X : B → MvPolynomial B F)) P).totalDegree ≤ P.totalDegree := by
  classical
  let Z := Sum.elim (C ∘ x) (X : B → MvPolynomial B F)
  have hv (i : A ⊕ B) : (Z i).totalDegree ≤ 1 := by cases i <;> simp [Z]
  conv_lhs => rw [P.as_sum,map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  change (C (P.coeff d) : MvPolynomial B F).totalDegree +
    (∏ i ∈ d.support, Z i ^ d i).totalDegree ≤ _
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_)
    (show (∑ i ∈ d.support, d i) ≤ P.totalDegree from le_totalDegree hd))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hv i))

theorem finalJetPolynomial_degree [NumberField F] {J d : ℕ} {H G : ℝ}
    (hd : f.totalDegree ≤ d) (hχ : ∀ i, (χ i).totalDegree ≤ 1)
    (hq : ∀ i, (q₀ i).totalDegree ≤ 1)
    (hf : jointEnvelope (K := F) (fun a => ∃ m,
      (rename (Sum.inl (β := FinalParam I J₀ C₀)) f).coeff m = a) H)
    (hw : jointEnvelope (K := F) (fun a => ∃ i j m,
      (finalJetField curve u₀ n₀ row col χ q₀ label e c i j).coeff m = a) G)
    (k : Fin n → ℕ) (hk : (∑ i, k i) ≤ J) :
    (finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c z f k).totalDegree ≤ d + J*4 := by
  refine (finalJetSpecialize_degree z _).trans ?_
  exact (mixedJetPoly_cost (finalJetField curve u₀ n₀ row col χ q₀ label e c)
    (fun _ : Unit => rename Sum.inl f) J d 4 H G
    (fun _ => (totalDegree_rename_le _ _).trans hd)
    (finalJetField_degree curve u₀ n₀ row col χ q₀ label e c hχ hq)
    (hf.mono (by rintro _ ⟨_,m,hm⟩; exact ⟨m,hm⟩) le_rfl) hw).1 ()
      ⟨k,(mem_discIndices _ _ _).mpr hk⟩

#print axioms finalJetPolynomial_degree
end
end Q484.Signed.Direct
