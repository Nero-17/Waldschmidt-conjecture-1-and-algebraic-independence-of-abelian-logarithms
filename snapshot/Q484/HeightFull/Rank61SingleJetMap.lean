import Q484.HeightFull.Rank61SingleODE
import Q484.HeightFull.JetBaseValue
import Q484.HeightFull.ChosenTransportMatrix

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Mixed Q484.HeightFull MvPolynomial
open scoped Classical
set_option maxHeartbeats 1800000

theorem rank61SingleJetMap {F I J : Type} [Field F] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    {d D : ℕ} (f : Fin D ≃ Col I J) (e : Fin d ≃ SingleCol I J) (row col : J → I)
    (n g₂ : F) (τ : F →+* ℂ) (x : MarkParam I J → F)
    (q : MvPolynomial (ChosenGenerator I J) F) (k : Fin d → ℕ) :
    let π := e.symm ∘ collapseCol ∘ f
    let W := fun (i : Fin D) (j : ChosenGenerator I J) =>
      ∑ s, C (shearMatrix row col x s (f i)) * chosenGeneratorField n g₂ s j
    let W' := fun (i : Fin D) (j : ChosenGenerator I J) =>
      ∑ s, C (shearMatrix row col (τ ∘ x) s (f i)) * MvPolynomial.map τ (chosenGeneratorField n g₂ s j)
    MvPolynomial.map τ (mixedJetPoly (rank61SingleFields π W) (fun _ : Unit => q) () k) =
      mixedJetPoly (rank61SingleFields π W') (fun _ : Unit => MvPolynomial.map τ q) () k := by
  intro π W W'
  have he : τ.comp (eval x) = eval₂Hom τ (τ ∘ x) := by
    ext i <;> simp
  have hs (s t : Col I J) :
      τ (shearMatrix row col x s t) = shearMatrix row col (τ ∘ x) s t := by
    have hx : eval x (chosenTransportMatrix row col F s t) = shearMatrix row col x s t :=
      congrArg (fun M => M s t) (chosenTransportMatrix_eval row col x)
    rw [← hx, ← RingHom.comp_apply, he]
    exact congrArg (fun M => M s t) (chosenTransportMatrix_map row col τ (τ ∘ x))
  have hw : (fun i j => MvPolynomial.map τ (rank61SingleFields π W i j)) =
      rank61SingleFields π W' := by
    funext i j
    simp only [rank61SingleFields, W, W', map_sum, apply_ite, map_zero, map_mul,
      MvPolynomial.map_C, hs]
  rw [mixedJetPoly_map, hw]

#print axioms rank61SingleJetMap
end Q484.HeightGrid
