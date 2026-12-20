import Q484.CrystalFull.TransportCrystalField
import Q484.CrystalFull.TransportUnramifiedPick
import Q484.Crystal.TraceTransportBallComplete
namespace Q484.CrystalFull
open MvPowerSeries Q484.Crystal IsLocalRing
variable {K D : Type} [NormedField D] [CharZero D] [IsUltrametricDist D] [CompleteSpace D]
  [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
  {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
local notation "Ball" => traceTransportBall K
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true

theorem transportCrystalPick
    (i : D →+* K) (hi : Isometry i)
    (H H' : WeierstrassCurve (traceTransportBall D)) [H.IsElliptic] [H'.IsElliptic]
    (same : H.map (residue _) = H'.map (residue _))
    (k : Subfield (ResidueField Ball)) [Finite k] [CharP k p]
    (E : WeierstrassCurve k) [E.IsElliptic]
    (hs : (H.map (transportBallEmbedding i hi)).map (residue _) = E.map k.subtype) :
    letI := transport_ball_algebra p K
    let j := transportBallEmbedding i hi
    ∃ (r : ℕ), Nat.card k = p^r ∧
    ∃ (W : WeierstrassCurve Ball) (_ : W.IsElliptic),
      W.map (residue _) = E.map k.subtype ∧
      ∃ U, TransportLineIntrinsic H H' U ∧ (U⁻¹).det = 1 ∧
        (∀ V, TransportLineIntrinsic H H' V → V = U) ∧
        ∀ C, CrystalShortCompare p r (H.map j) (H'.map j) W C ↔ C = (U⁻¹).map i := by
  letI := transport_ball_algebra p K
  intro j
  have hπ : ‖(p:K)‖ = 1/(p:ℝ) := by
    rw [← map_natCast (algebraMap ℚ_[p] K),norm_algebraMap,norm_one,mul_one,Padic.norm_p,one_div]
  have small : ‖(p:K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K),norm_algebraMap,norm_one,mul_one]
    exact Padic.norm_p_lt_one
  letI := trace_transport_ball_complete (K:=K) p
    (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) small
  obtain ⟨S,_,_,comp,δ,_,_,red,J,hJ,good,r,card,hq,hpow,hx,cm,hu,hball,hf,inj,hp⟩ :=
    transport_unramified_pick hπ k E
  let f := (traceTransportBall K).subtype.comp S.val.toRingHom
  have mark : E.map k.subtype = J.map ((residue Ball).comp (f.codRestrict Ball hf)) := by
    rw [← hJ]
    ext1 <;> exact red _
  let W := (jetModelUniversal J).map (traceIntegralConstant f hf)
  refine ⟨r,card,W,inferInstance,?_,transportCrystalField i hi hq hpow hx hu hball f hf inj hp hπ J H H' same (hs.trans mark)⟩
  rw [mark]
  ext1 <;> simp [W,jetModelUniversal,WeierstrassCurve.map,traceIntegralConstant] <;> rfl
#print axioms transportCrystalPick
end Q484.CrystalFull
