import Q484.SignedFull.DirectPsiRawPhysical
import Q484.HeightFull.ChosenIdealWord
import Q484.Readout.FlowMass
namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull Q484.HeightGrid Q484.Smooth Q484.Readout MvPolynomial NumberField
open scoped Classical NumberField
noncomputable section
variable {I J F : Type} [Field F] [NumberField F] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (n : ℕ) (g₂ : PsiAxis I → F) (t : I → F) (row col : J → I) (e : Fin d ≃ Col I J)
set_option maxHeartbeats 2500000
def rawPsiManyField (i : Fin d) : PsiGenerator I J → MvPolynomial (PsiGenerator I J) F :=
  fun j => match j with
  | .inl (.inr (.inl (a,r))) => rawPsiField n (g₂ a) t row col e i (.inl (.inr (.inl (a,r))))
  | j => rawPsiField n 0 t row col e i j
end
end Q484.Signed.Direct
