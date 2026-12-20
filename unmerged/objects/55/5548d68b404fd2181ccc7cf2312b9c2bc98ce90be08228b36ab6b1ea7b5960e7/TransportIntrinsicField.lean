import Q484.CrystalFull.TransportIntrinsicDescend
import Q484.CrystalFull.TransportFiveMap
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing
variable {K E : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedField E] [CharZero E] [IsUltrametricDist E] [CompleteSpace E]
local notation "Ball" => traceTransportBall K

def transportBallEmbedding (ι : K →+* E) (hi : Isometry ι) : Ball →+* traceTransportBall E :=
  (ι.comp (traceTransportBall K).subtype).codRestrict (traceTransportBall E) (by
    intro x
    change ‖ι x‖ ≤ 1
    rw [← dist_zero_right, ← map_zero ι, hi.dist_eq, dist_zero_right]
    exact x.property)

theorem TransportLineIntrinsic.descend
    (ι : K →+* E) (hi : Isometry ι)
    {H H' : WeierstrassCurve Ball} {T : Matrix (Fin 2) (Fin 2) E}
    (same : H.map (residue _) = H'.map (residue _))
    (p : K) (hp : p ≠ 0) (hs : ‖p‖ < 1)
    (a : TransportLineIntrinsic (H.map (transportBallEmbedding ι hi))
      (H'.map (transportBallEmbedding ι hi)) T) :
    ∃ U, TransportLineIntrinsic H H' U ∧ U.map ι = T ∧
      ∀ V, TransportLineIntrinsic H H' V → V = U := by
  let j := transportBallEmbedding ι hi
  have hj : ∀ x : Ball, (j x : E) = ι x := fun _ => rfl
  obtain ⟨U,hU,e⟩ := TransportLineIntrinsic.descendAlong ι hi j hj same p hp hs a
    (fun _ _ h => TransportLineFive.descend ι hi j hj h)
  exact ⟨U,hU,e,fun _ h => h.unique hU same p hp hs⟩
#print axioms TransportLineIntrinsic.descend
end Q484.CrystalFull
