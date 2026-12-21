import Q484.Main.ReceivingTranslation
import Q484.Readout.GridTube

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Main
open Q484.Geometry Q484.Division Q484.Readout

set_option backward.isDefEq.respectTransparency false

variable {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {d N : ℕ} [NeZero N]

theorem gridSampleY (σ : F →ₐ[K] L) (P : E.points) (Q : fieldRows E.total F)
    (label : (Fin d → ZMod N) →+ fieldRows E.total F)
    (hQ : N • receivingPoints E σ Q = restrictPoints E.total (fieldPointArrow K L) P)
    (x : FullGrid (Fin d) N) :
    N • receivingPoints E σ (gridBlock Q label x none) =
      x.1.val • restrictPoints E.total (fieldPointArrow K L) P := by
  have ht : N • receivingPoints E σ (label x.2.1) = 0 := by
    rw [← map_nsmul, kummer_label_torsion, map_zero]
  rw [gridBlock, map_add, map_nsmul, smul_add, ht, add_zero,
    smul_comm N x.1.val, hQ]

theorem gridSampleYColumn (σ : F →ₐ[K] L) (Q : fieldRows E.total F)
    (label : (Fin d → ZMod N) →+ fieldRows E.total F)
    (x : FullGrid (Fin d) N) (j : Fin d) :
    N • receivingPoints E σ (gridBlock Q label x (some j)) = 0 := by
  rw [gridBlock, ← map_nsmul, kummer_label_torsion, map_zero]

end Q484.Main
#print axioms Q484.Main.gridSampleY
#print axioms Q484.Main.gridSampleYColumn
