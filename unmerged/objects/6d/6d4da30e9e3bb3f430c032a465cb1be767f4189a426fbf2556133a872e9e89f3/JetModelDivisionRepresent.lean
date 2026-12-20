import Q484.CrystalFull.JetModelAffineQuotient
import Q484.CrystalFull.JetModelDivisionIdeal
namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve.Affine MvPolynomial
set_option maxHeartbeats 1200000
variable {A : Type} [CommRing A]

theorem jetModelDivisionRepresent (W : WeierstrassCurve A) [W.IsElliptic] (N : ℕ)
    [Module.Finite A (MvPolynomial Bool A ⧸ jetModelDivisionIdeal W N)]
    [Algebra.Etale A (MvPolynomial Bool A ⧸ jetModelDivisionIdeal W N)]
    (rank : Module.finrank A (MvPolynomial Bool A ⧸ jetModelDivisionIdeal W N) + 1 = N^2)
    (criterion : ∀ (F : Type) [Field F] [DecidableEq F] [Algebra A F], ∀ x y : F,
      ∀ h : (W.map (algebraMap A F)).toAffine.Nonsingular x y,
      ((W.map (algebraMap A F)).ΨSq N).eval x = 0 ↔
        N • (Point.some x y h : (W.map (algebraMap A F)).toAffine.Point) = 0) :
    JetModelEtaleTorsion W N := by
  refine jetModelAffineQuotient W N (jetModelDivisionIdeal W N) rank ?_
  intro F _ _ _ v
  rw [jetModelDivisionIdeal_zeros,equation_iff_nonsingular]
  exact ⟨fun ⟨h,e⟩ => ⟨h,(criterion F _ _ h).mp e⟩,
    fun ⟨h,e⟩ => ⟨h,(criterion F _ _ h).mpr e⟩⟩
end Q484.CrystalFull
