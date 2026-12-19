import Q484.HeightFull.Rank61SingleGridJet
import Q484.HeightFull.ChosenSymbolicJet
namespace Q484.HeightGrid
open Q484.Mixed Q484.Crystal Q484.Height MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {I J A F : Type} [Field F] [Fintype A]
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    {d D : ℕ} (f : Fin D ≃ Col I J) (e : Fin d ≃ SingleCol I J)
    (row col : J → I) (W : Col I J → A → MvPolynomial A F)
    (point : A → F) (q : MvPolynomial A (MvPolynomial (MarkParam I J) F))

def rank61SingleSymbolic (k : Fin d → ℕ) : MvPolynomial (MarkParam I J) F :=
  chosenSymbolicJet (fun i j => ∑ l : Fin D, if e.symm (collapseCol (f l)) = i then
    chosenMarkedField f row col W l j else 0) q (C ∘ point) k

theorem rank61SingleSymbolic_eval (x : MarkParam I J → F) (k : Fin d → ℕ) :
    eval x (rank61SingleSymbolic f e row col W point q k) =
      eval point (mixedJetPoly (rank61SingleFields (e.symm ∘ collapseCol ∘ f)
        (fun i j => ∑ s, C (shearMatrix row col x s (f i)) * W s j))
        (fun _ : Unit => MvPolynomial.map (eval x) q) () k) := by
  let V := fun i j => ∑ l : Fin D, if e.symm (collapseCol (f l)) = i then
    chosenMarkedField f row col W l j else 0
  have h := chosenSymbolicJet_eval (RingHom.id F) x V q (C ∘ point) k
  have he : eval₂Hom (RingHom.id F) x = eval x := by ext <;> simp
  dsimp only at h
  rw [he] at h
  have hc : (eval x) ∘ (C ∘ point) = point := by funext i; simp
  have hm (p : MvPolynomial A F) :
      MvPolynomial.map (eval x) (MvPolynomial.map (C : F →+* MvPolynomial (MarkParam I J) F) p) = p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | mul_X _ _ ha => simp only [map_mul,MvPolynomial.map_X,ha]
  have ht (s t : Col I J) :
      eval x (chosenTransportMatrix row col F s t) = shearMatrix row col x s t :=
    congrArg (fun M => M s t) (chosenTransportMatrix_eval row col x)
  have hv : (fun i j => MvPolynomial.map (eval x) (V i j)) =
      rank61SingleFields (e.symm ∘ collapseCol ∘ f)
        (fun i j => ∑ s, C (shearMatrix row col x s (f i)) * W s j) := by
    funext i j
    simp only [V, rank61SingleFields, Function.comp_apply, chosenMarkedField,
      map_sum, apply_ite, map_zero, map_mul, MvPolynomial.map_C, ht, hm]
  rw [hc,hv] at h
  exact h

#print axioms rank61SingleSymbolic_eval
end
end Q484.HeightGrid