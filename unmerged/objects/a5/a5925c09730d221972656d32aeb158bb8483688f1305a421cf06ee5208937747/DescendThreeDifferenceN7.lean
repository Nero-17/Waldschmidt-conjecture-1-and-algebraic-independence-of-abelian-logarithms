import Q484.CrystalFull.DescendThreeAllN7
namespace Q484.ChartPhysical
open Q484.Crystal Q484.CrystalFull Q484.Height WeierstrassCurve.Affine
theorem descendThreeDifferenceN7 {M : Type} [Field M] [DecidableEq M] [CharZero M]
    (D : WeierstrassCurve M) {N : ℕ} [NeZero N] (B : Point D.toAffine → M)
    (law : JetModelSlopeLaw D D (AddEquiv.refl (killedBy N (Point D.toAffine))) B)
    (P T : Point D.toAffine) (hp : N • P = 0) (ht : N • T = 0)
    (np : P ≠ 0) (nt : T ≠ 0)
    (se : affineCoords D.toAffine P false ≠ affineCoords D.toAffine T false) :
    B (P + T) = B P + B T -
      ((2 * affineCoords D.toAffine P true + D.a₁ * affineCoords D.toAffine P false + D.a₃) -
       (2 * affineCoords D.toAffine T true + D.a₁ * affineCoords D.toAffine T false + D.a₃)) /
      (2 * ((affineCoords D.toAffine P false + D.b₂ / 12) -
            (affineCoords D.toAffine T false + D.b₂ / 12))) := by
  obtain ⟨a,b,c,d,f,h₁,h₂,h₃,h₄⟩ := law P T hp ht np nt se
  rw [jetLabelPoint_val _ P hp, jetLabelPoint_val _ T ht] at h₄
  change f - c - d = ((2 * affineCoords D.toAffine P true + D.a₁ * affineCoords D.toAffine P false + D.a₃) -
       (2 * affineCoords D.toAffine T true + D.a₁ * affineCoords D.toAffine T false + D.a₃)) /
      (2 * ((affineCoords D.toAffine P false + D.b₂ / 12) -
            (affineCoords D.toAffine T false + D.b₂ / 12))) at h₄
  rw [← h₄]
  change B P - D.a₁/2 = a - c - D.a₁/2 at h₁
  change B T - D.a₁/2 = b - d - D.a₁/2 at h₂
  change B (P + T) - D.a₁/2 = a + b - f - D.a₁/2 at h₃
  linear_combination h₃ - h₁ - h₂
#print axioms descendThreeDifferenceN7
end Q484.ChartPhysical
