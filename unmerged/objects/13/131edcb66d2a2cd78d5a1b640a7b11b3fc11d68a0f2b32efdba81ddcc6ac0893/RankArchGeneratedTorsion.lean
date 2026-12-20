import Q484.HeightComplex.RankArchPlaneCast
import Q484.HeightFull.OrbitCoverCenterLines
import Q484.HeightFull.ReceiveLabelCard
import Q484.CrystalFull.JetModelSlopeAlgebraic
import Q484.HeightFull.GridModelEquiv
namespace Q484.HeightFull
open Q484.Height Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
set_option maxHeartbeats 2000000
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    {A : Type} [AddCommGroup A] {N : ℕ}
theorem rankArchGeneratedTorsion (K : Type) [Field K] [NumberField K] [Algebra K F]
    (B : WeierstrassCurve.Affine ℤ) (pos : 0 < N) (coords : killedBy N A ≃+ ZMod N × ZMod N) :
    let g₂ := algebraMap ℚ K ((B.c₄ : ℚ)/12)
    let g₃ := algebraMap ℚ K ((B.c₆ : ℚ)/216)
    let M₀ := WeierstrassCurve.map B (Int.castRingHom F)
    let D₀ := (markedShort g₂ g₃).baseChange F
    ∀ [M₀.IsElliptic] [D₀.IsElliptic] (_ : A ≃+ D₀.Point),
    Nat.card (killedBy N M₀.toAffine.Point) = N^2 ∧
    ∃ b₀, JetModelSlopeLaw M₀ M₀ (AddEquiv.refl (killedBy N M₀.toAffine.Point)) b₀ := by
  intro g₂ g₃ M₀ D₀ _ _ φ
  obtain ⟨r4,r6,_⟩ := rankArchPlaneCast K B (RingHom.id F)
  let θ := φ.trans (gridModelEquiv M₀.toAffine D₀ (map_zero (algebraMap K F))
    (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) r4 r6).symm
  have card := complexTorsion_card_of_basis N ((centerRestrict N θ).symm.trans coords) pos.ne'
  exact ⟨card,jetModelSlope_algebraic M₀ M₀ (AddEquiv.refl _) pos card⟩
#print axioms rankArchGeneratedTorsion
end Q484.HeightFull
