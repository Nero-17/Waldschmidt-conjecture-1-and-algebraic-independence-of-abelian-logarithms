import Q484.HeightFull.ChosenSignedPointIntegral
import Q484.HeightFull.ChosenSignedPointFinite

namespace Q484.Height
open Q484.Crystal Q484.CrystalFull Q484.Signed.Direct

theorem signed_point_integral_model {k F : Type} [Field k] [DecidableEq k]
    [Field F] [DecidableEq F] [NumberField F]
    (D : WeierstrassCurve k) (E : WeierstrassCurve F) {N : ℕ}
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (pos : 0 < N) (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (b : D.toAffine.Point → F) (law : JetModelSlopeLaw D E e b)
    (h1 : IsIntegral ℤ E.a₁) (h2 : IsIntegral ℤ E.a₂)
    (h3 : IsIntegral ℤ E.a₃) (h4 : IsIntegral ℤ E.a₄) (h6 : IsIntegral ℤ E.a₆)
    (T : D.toAffine.Point) (ht : N • T = 0) (nt : T ≠ 0) :
    let x := affineCoords E.toAffine (jetLabelPoint e T) false
    let y := affineCoords E.toAffine (jetLabelPoint e T) true
    ∀ i : Fin 3, IsIntegral ℤ (((12*N^4:ℕ):F) * ![x+E.b₂/12,2*y+E.a₁*x+E.a₃,b T] i) := by
  have two : IsIntegral ℤ (2:F) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=F) 2)
  have four : IsIntegral ℤ (4:F) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=F) 4)
  refine signed_point_integral_fin D E e pos card b law ?_ ?_ ?_ ?_ T ht nt
  · unfold WeierstrassCurve.b₂
    first | exact (h1.pow 2).add (four.mul h2) | exact (h1.mul h1).add (four.mul h2)
  · unfold WeierstrassCurve.b₄
    first | exact (two.mul h4).add (h1.mul h3) | exact (h1.mul h3).add (two.mul h4)
  · unfold WeierstrassCurve.b₆
    first | exact (h3.pow 2).add (four.mul h6) | exact (h3.mul h3).add (four.mul h6)
  · intro P hp np
    rw [jetLabelPoint_val e P hp]
    refine signed_torsion_x_integral E h1 h2 h3 h4 h6 N pos _ (e.symm ⟨P,hp⟩).property ?_
    intro hz
    have eq : e.symm ⟨P,hp⟩ = 0 := Subtype.ext hz
    exact np (congrArg Subtype.val (e.symm.injective (eq.trans (map_zero e.symm).symm)))

#print axioms signed_point_integral_model
end Q484.Height
