import Q484.SignedFull.DirectPsiChart
import Q484.SignedFull.DirectPsiHom
import Q484.SignedFull.DirectPsiInverse
import Q484.HeightFull.ChosenTotalIndex
namespace Q484.Signed.Direct
open Q484.Crystal Q484.HeightGrid MvPolynomial
noncomputable section
variable {I J F : Type} [Field F]
abbrev PsiSeries (I J F : Type) [Field F] := ChosenTotalSeries I J (ChosenGenerator I J) F
def psiInitial (a : ChosenGenerator I J) : PsiSeries I J F :=
  PowerSeries.C (C (X a))
def psiSubstitution (row col : J → I)
    (W : I → Fin 3 → PsiSeries I J F)
    (tor : J → Bool → PsiSeries I J F) : PsiGenerator I J → PsiSeries I J F
  | .inl (.inr (.inl (.inl i,r))) => W i r
  | .inl (.inr (.inr (j,b))) => psiInitial (.inr (.inr (j,b))) * tor j b
  | .inl g => psiInitial g
  | .inr j => psiInverse (.inr (col j)) (W (row j) 1)

theorem psiSubstitution_hom (row col : J → I)
    (W : I → Fin 3 → PsiSeries I J F)
    (tor : J → Bool → PsiSeries I J F)
    (hw : ∀ i r h, (PowerSeries.coeff h (W i r)).IsHomogeneous h)
    (ht : ∀ j b h, (PowerSeries.coeff h (tor j b)).IsHomogeneous h)
    (g : PsiGenerator I J) :
    ∀ h, (PowerSeries.coeff h (psiSubstitution row col W tor g)).IsHomogeneous h := by
  rcases g with ((u | (⟨i|i,r⟩ | ⟨j,b⟩)) | j)
  · exact psiHom_const _
  · exact hw i r
  · exact psiHom_const _
  · exact psiHom_mul (psiHom_const _) (ht j b)
  · exact psiInverse_homogeneous _ _ (hw (row j) 1)
def psiTotal (row col : J → I)
    (W : I → Fin 3 → PsiSeries I J F)
    (tor : J → Bool → PsiSeries I J F) (p : MvPolynomial (PsiGenerator I J) F) :
    PsiSeries I J F :=
  eval₂Hom ((PowerSeries.C.comp C).comp C) (psiSubstitution row col W tor) p
theorem psiTotal_hom (row col : J → I)
    (W : I → Fin 3 → PsiSeries I J F)
    (tor : J → Bool → PsiSeries I J F)
    (hw : ∀ i r h, (PowerSeries.coeff h (W i r)).IsHomogeneous h)
    (ht : ∀ j b h, (PowerSeries.coeff h (tor j b)).IsHomogeneous h)
    (p : MvPolynomial (PsiGenerator I J) F) :
    ∀ h, (PowerSeries.coeff h (psiTotal row col W tor p)).IsHomogeneous h :=
  psiHom_eval C _ (psiSubstitution_hom row col W tor hw ht) p
#print axioms psiTotal_hom
end
end Q484.Signed.Direct

