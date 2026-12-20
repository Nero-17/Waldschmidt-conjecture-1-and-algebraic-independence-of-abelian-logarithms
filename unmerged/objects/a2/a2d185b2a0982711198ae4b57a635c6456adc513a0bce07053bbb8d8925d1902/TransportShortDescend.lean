import Q484.CrystalFull.TransportIntrinsicField
import Q484.CrystalFull.TransportCrystalCompare
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing
variable {K E : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedField E] [CharZero E] [IsUltrametricDist E] [CompleteSpace E]
local notation "Ball" => traceTransportBall K
set_option maxHeartbeats 2500000

theorem transportShortDescend
    (ι : K →+* E) (hi : Isometry ι)
    {H H' : WeierstrassCurve Ball} [H.IsElliptic] [H'.IsElliptic]
    (same : H.map (residue _) = H'.map (residue _))
    (p : K) (hp : p ≠ 0) (hs : ‖p‖ < 1)
    {ℓ r : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] (traceTransportBall E)]
    (W : WeierstrassCurve (traceTransportBall E)) [W.IsElliptic] :
    let j := transportBallEmbedding ι hi
    (∃ T, TransportLineIntrinsic (H.map j) (H'.map j) T ∧ (T⁻¹).det = 1 ∧
      ∀ C, CrystalShortCompare ℓ r (H.map j) (H'.map j) W C ↔ C = T⁻¹) →
    ∃ U, TransportLineIntrinsic H H' U ∧ (U⁻¹).det = 1 ∧
      (∀ V, TransportLineIntrinsic H H' V → V = U) ∧
      ∀ C, CrystalShortCompare ℓ r (H.map j) (H'.map j) W C ↔ C = (U⁻¹).map ι := by
  intro j input
  obtain ⟨T,line,det,cmp⟩ := input
  obtain ⟨U,hU,eq,uniq⟩ := TransportLineIntrinsic.descend ι hi same p hp hs line
  have dt : T.det = 1 := by simpa using det
  have du : U.det = 1 := by
    apply hi.injective
    rw [RingHom.map_det,map_one]
    change (U.map ι).det = 1
    rw [eq,dt]
  have inv : (U⁻¹).map ι = T⁻¹ := by
    have mul : (U⁻¹).map ι * T = 1 := by
      rw [← eq, ← Matrix.map_mul,Matrix.nonsing_inv_mul _ (by rw [du]; exact isUnit_one)]
      simp
    exact Matrix.inv_eq_left_inv mul |>.symm
  refine ⟨U,hU,by simp [du],uniq,?_⟩
  intro C
  rw [inv]
  exact cmp C
#print axioms transportShortDescend
end Q484.CrystalFull
