import Q484.SignedFull.DirectPsiManyCoordPeriod
namespace Q484.JointCrystal
open Q484.HeightFull Q484.Signed.Direct WeierstrassCurve.Affine
open scoped PeriodPair
set_option maxHeartbeats 1200000

theorem entry75ShortNonsingular {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (L : PeriodPair) (h2 : L.g₂ = g₂) (h3 : L.g₃ = g₃) (v : ℂ) (hv : v ∉ L.lattice) :
    (markedShort g₂ g₃).Nonsingular (℘[L] v) (℘'[L] v / 2) := by
  apply (markedShort g₂ g₃).equation_iff_nonsingular.mp
  rw [equation_iff]
  have he := L.derivWeierstrassP_sq v hv
  rw [h2,h3] at he
  simp only [markedShort]
  linear_combination he / 4

theorem entry75ShortNonsingularOfLong (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (L : PeriodPair) (h2 : L.g₂ = W.c₄ / 12) (h3 : L.g₃ = W.c₆ / 216)
    (v : ℂ) (hv : v ∉ L.lattice) :
    (markedShort (W.c₄ / 12) (W.c₆ / 216)).Nonsingular (℘[L] v) (℘'[L] v / 2) := by
  haveI : (markedShort (W.c₄ / 12) (W.c₆ / 216)).IsElliptic := by
    rw [← psiShortChange_eq]
    infer_instance
  exact entry75ShortNonsingular L h2 h3 v hv
#print axioms entry75ShortNonsingular
#print axioms entry75ShortNonsingularOfLong
end Q484.JointCrystal
