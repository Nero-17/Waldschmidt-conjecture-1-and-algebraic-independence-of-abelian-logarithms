import Q484.HeightFull.Rank61SingleRow
import Q484.SignedFull.DirectPsiRawFieldCost

namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull Q484.HeightGrid Q484.Smooth Q484.Readout MvPolynomial NumberField
open scoped Classical NumberField
variable {I J F : Type} [Field F] [NumberField F] {D d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (n : ℕ) (g₂ : F) (t : I → F) (row col : J → I) (e : Fin D ≃ Col I J)
    (π : Fin D → Fin d)

theorem rank61SingleFieldDeg (i : Fin d) (j : PsiGenerator I J) :
    (rank61SingleFields π (rawPsiField n g₂ t row col e) i j).totalDegree ≤ 3 := by
  unfold rank61SingleFields
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
  split
  · exact rawPsiField_deg n g₂ t row col e l j
  · simp

theorem rank61SingleFieldClear {Z : Ideal (𝓞 F)}
    (h2 : IdealClears Z (2:F)⁻¹) (hg : IdealClears Z (g₂/2))
    (ht : ∀ i, IdealClears Z (t i)) (i : Fin d) (j : PsiGenerator I J) :
    gridIdealClear (Z^2) (rank61SingleFields π (rawPsiField n g₂ t row col e) i j) := by
  unfold rank61SingleFields
  refine gridIdealClear.sum _ _ _ fun l _ => ?_
  split
  · exact rawPsiField_clear n g₂ t row col e h2 hg ht l j
  · exact gridIdealClear.zero _

#print axioms rank61SingleFieldDeg
#print axioms rank61SingleFieldClear
end Q484.Signed.Direct
