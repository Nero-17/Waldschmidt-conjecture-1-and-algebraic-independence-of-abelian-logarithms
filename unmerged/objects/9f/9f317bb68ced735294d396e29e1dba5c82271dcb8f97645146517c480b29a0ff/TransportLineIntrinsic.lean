import Q484.CrystalFull.TransportLineFive
import Q484.CrystalFull.JetModelBallShift
import Q484.CrystalFull.TransportActualFiber
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
local notation "Ball" => traceTransportBall K
def TransportLineIntrinsic (H H' : WeierstrassCurve Ball) (T : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ∀ (u : Ball) (d : Fin 5 → Ball), ‖(u:K)‖ < 1 →
    (∀ j, jetModelCoeffs H' j = jetModelCoeffs H j + u*d j) → TransportLineFive H d (u:K) T

theorem TransportLineIntrinsic.unique {H H' : WeierstrassCurve Ball}
    {T T' : Matrix (Fin 2) (Fin 2) K} (a : TransportLineIntrinsic H H' T)
    (b : TransportLineIntrinsic H H' T') (same : H.map (residue _) = H'.map (residue _))
    (p : K) (hp : p ≠ 0) (hs : ‖p‖ < 1) : T = T' := by
  have small (z : Ball) (e : residue Ball z = 0) : ‖(z:K)‖ < 1 := by
    have h := (jetModelBall_residue_eq_iff z 0).mp (e.trans (map_zero _).symm)
    simpa using h
  obtain ⟨u,d,_,hu,diff⟩ := jetModelBallShift_reduction (residue Ball) small H H' same p hp hs
  exact (a u d hu diff).unique (b u d hu diff)

theorem TransportLineIntrinsic.unshift {H H' : WeierstrassCurve Ball}
    {T : Matrix (Fin 2) (Fin 2) K} (c : Ball)
    (a : TransportLineIntrinsic (transportVertical c • H) (transportVertical c • H') T) :
    TransportLineIntrinsic H H' T := by
  intro u d hu diff
  exact (transportLineFive_vertical H d c u T).mp (a u _ hu (jetModelVerticalAdd H H' c u d diff))
#print axioms TransportLineIntrinsic.unique
#print axioms TransportLineIntrinsic.unshift
end Q484.CrystalFull
