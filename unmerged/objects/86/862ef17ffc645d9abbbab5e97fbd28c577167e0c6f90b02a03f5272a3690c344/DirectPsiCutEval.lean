import Q484.SignedFull.DirectPsiSplit
import Q484.SignedFull.DirectPsiParam
import Q484.HeightFull.ChosenPsiJet
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial
noncomputable section
variable {F K I J T : Type} [Field F] [CommRing K] [Fintype I] [Fintype J]
def directPsiPiece {h : ℕ} (c : I → F) (idx : Fin h → MarkParam I J)
    (q : MvPolynomial (ChosenGenerator I J) F) (m : ChosenGenerator I J →₀ ℕ) :
    MvPolynomial (MarkIndex I J ⊕ PsiMoving I J) F :=
  rename Sum.inl (directPsiFactor c idx) * rename Sum.inr (psiMovingPoly q m)

theorem directPsiCut_eval (φ : F →+* K) (z : MarkParam I J → K)
    (x : ChosenGenerator I J → K) (terms : ℕ → Finset T)
    (q : ℕ → T → MvPolynomial (ChosenGenerator I J) F)
    (index : ∀ h, T → Fin h → MarkParam I J) (c : I → F) (cut : ℕ) :
    eval₂Hom (eval₂Hom φ z) x (chosenPsiCut terms q index c cut) =
    ∑ h ∈ Finset.range (cut+1), ∑ t ∈ terms h, ∑ m ∈ (q h t).support,
      eval₂Hom φ (Sum.elim (fun i => z (.inl i)) (fun i => x (psiSplitEquiv I J (.inl i))))
        (directPsiPiece c (index h t) (q h t) m) *
      eval₂Hom φ (fun i => x (psiSplitEquiv I J (.inr i))) (psiFixedPoly F m) := by
  have hp : (eval₂Hom (eval₂Hom φ z) x).comp (MvPolynomial.map C) = eval₂Hom φ x := by
    ext <;> simp
  unfold chosenPsiCut
  simp only [map_sum]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul,eval₂Hom_C,← RingHom.comp_apply, hp,psiSplit_eval,Finset.mul_sum]
  have he : eval₂Hom φ z (∏ j, smallCoordinate c (index h t j)) =
      eval₂Hom φ (fun i => z (.inl i)) (directPsiFactor c (index h t)) := by
    rw [directPsiFactor_eval,map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    cases index h t j <;> simp [smallCoordinate]
  rw [he]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [directPsiPiece, map_mul, eval₂Hom_rename, mul_assoc]
  rfl
#print axioms directPsiCut_eval
end
end Q484.Signed.Direct

