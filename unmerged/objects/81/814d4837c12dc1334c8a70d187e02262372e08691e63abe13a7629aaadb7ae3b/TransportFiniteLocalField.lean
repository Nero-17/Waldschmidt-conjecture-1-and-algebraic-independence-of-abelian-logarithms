import Q484.CrystalFull.TransportCrystalPick
import Q484.CrystalFull.TransportFiniteResidue
import Q484.CrystalFull.TransportCpResidue
import Q484.CrystalFull.TransportCpIsometry
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing
variable (p : ℕ) [Fact p.Prime] {D : Type} [NormedField D] [CharZero D]
  [IsUltrametricDist D] [CompleteSpace D] [NormedAlgebra ℚ_[p] D] [FiniteDimensional ℚ_[p] D]
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true

theorem transportCrystalFinite
    (H H' : WeierstrassCurve (traceTransportBall D)) [H.IsElliptic] [H'.IsElliptic]
    (same : H.map (residue _) = H'.map (residue _)) :
    letI := transport_ball_algebra p ℂ_[p]
    ∃ U, TransportLineIntrinsic H H' U ∧ (U⁻¹).det = 1 ∧
      (∀ V, TransportLineIntrinsic H H' V → V = U) ∧
      ∃ (i : D →+* ℂ_[p]) (hi : Isometry i),
        (∀ a : ℚ_[p], i (algebraMap ℚ_[p] D a) = algebraMap ℚ_[p] ℂ_[p] a) ∧
        let j := transportBallEmbedding i hi
        ∃ r : ℕ, Nat.card (ResidueField (traceTransportBall D)) = p^r ∧
        ∃ (W : WeierstrassCurve (traceTransportBall ℂ_[p])) (_ : W.IsElliptic),
          W.map (residue _) = (H.map j).map (residue _) ∧
          ∀ C, CrystalShortCompare p r (H.map j) (H'.map j) W C ↔ C = (U⁻¹).map i := by
  letI := transport_ball_algebra p ℂ_[p]
  obtain ⟨fin,ch⟩ := transport_finite_residue p D
  obtain ⟨i,hi,base⟩ := transport_cp_isometry p D
  obtain ⟨k,fk,ck,eqk,E,good,hs⟩ := transport_cp_residue p i hi H
  obtain ⟨r,card,W,w,red,U,hU,det,uniq,cmp⟩ :=
    transportCrystalPick (p:=p) i hi H H' same k E hs
  refine ⟨U,hU,det,uniq,i,hi,base,r,?_,W,w,red.trans hs.symm,cmp⟩
  exact eqk.trans card
#print axioms transportCrystalFinite
end Q484.CrystalFull
