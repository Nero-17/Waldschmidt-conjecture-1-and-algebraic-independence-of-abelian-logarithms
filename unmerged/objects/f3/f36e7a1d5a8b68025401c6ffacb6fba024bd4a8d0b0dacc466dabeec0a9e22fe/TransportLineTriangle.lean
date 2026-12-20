import Q484.CrystalFull.JetManyFramesTriangle
import Q484.CrystalFull.TransportLineIntrinsic
import Q484.CrystalFull.TransportLineFrame
import Q484.CrystalFull.TransportShiftTarget
import Q484.CrystalFull.TransportVerticalModel
namespace Q484.Crystal
open MvPowerSeries Filter IsLocalRing Q484.CrystalFull
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 18000000

set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true

theorem transport_line_triangle
    {F : Type} [Field F] (O : ValuationSubring F) (ι : F →+* K)
    (α : O →+* traceTransportBall K) (H H' : WeierstrassCurve O)
    (c : O) (P₀ P₀' : Matrix (Fin 2) (Fin 2) F)
    (h : TransportShiftTarget (p:=p) O ι α H H' c P₀ P₀')
    (Y : WeierstrassCurve (traceTransportBall K)) [Y.IsElliptic]
    (hy : Y.map (residue _) = (H.map α).map (residue _)) :

    ∀ (Y' : WeierstrassCurve (traceTransportBall K)) [Y'.IsElliptic],
      Y'.map (residue _) = (H.map α).map (residue _) →
      ∃ C D T : Matrix (Fin 2) (Fin 2) K, TransportLineIntrinsic Y (H.map α) C ∧
        TransportLineIntrinsic Y' (H.map α) D ∧ TransportLineIntrinsic Y Y' T ∧ D * T = C := by
  intro Y' _ hy'
  letI := transport_ball_algebra p K
  unfold TransportShiftTarget at h
  refine h.elim fun R h0 => ?_
  refine h0.elim fun finit h1 => ?_
  refine h1.elim fun free h2 => ?_
  refine h2.elim fun compR h3 => ?_
  refine h3.elim fun J₀ h4 => ?_
  refine h4.elim fun goodJ h5 => ?_
  refine h5.elim fun r h6 => ?_
  refine h6.elim fun hq h7 => ?_
  refine h7.elim fun hc h8 => ?_
  refine h8.elim fun hx h9 => ?_
  refine h9.elim fun compM h10 => ?_
  refine h10.elim fun hu h11 => ?_
  refine h11.elim fun hv h12 => ?_
  refine h12.elim fun hf h13 => ?_
  refine h13.elim fun inj h14 => ?_
  refine h14.elim fun P h15 => ?_
  refine h15.elim fun B h16 => ?_
  refine h16.elim fun p0 h17 => ?_
  refine h17.elim fun b0 h18 => ?_
  refine h18.elim fun pb h19 => ?_
  refine h19.elim fun bp h20 => ?_
  refine h20.elim fun dp h21 => ?_
  refine h21.elim fun db h22 => ?_
  refine h22.elim fun bnd h23 => ?_
  refine h23.elim fun k h24 => ?_
  refine h24.elim fun U h25 => ?_
  refine h25.elim fun inv h26 => ?_
  refine h26.elim fun inv' h27 => ?_
  refine h27.elim fun s h28 => ?_
  refine h28.elim fun t h29 => ?_
  refine h29.elim fun has h30 => ?_
  refine h30.elim fun has' h31 => ?_
  refine h31.elim fun coord h32 => ?_
  refine h32.elim fun coord' h33 => ?_
  refine h33.elim fun lc h34 => ?_
  refine h34.elim fun cl h35 => ?_
  refine h35.elim fun ci h36 => ?_
  refine h36.elim fun cd h37 => ?_
  refine h37.elim fun li h38 => ?_
  refine h38.elim fun ld h39 => ?_
  refine h39.elim fun inter h40 => ?_
  refine h40.elim fun inter' h41 => ?_
  let Z := transportVertical (α c) • Y
  have hz : Z.map (residue _) = ((transportVertical c • H).map α).map (residue _) := by
    unfold Z
    rw [transport_vertical_curve H c α,transport_vertical_curve,transport_vertical_curve,hy]

  let Z' := transportVertical (α c) • Y'
  have hz' : Z'.map (residue _) = ((transportVertical c • H).map α).map (residue _) := by
    unfold Z'
    rw [transport_vertical_curve H c α,transport_vertical_curve,transport_vertical_curve,hy']
  obtain ⟨z,_,coordz,_⟩ := h41.2 Z hz
  obtain ⟨z',_,coordz',_⟩ := h41.2 Z' hz'
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hπ : ‖(p:K)‖ = 1/(p:ℝ) := by
    rw [← map_natCast (algebraMap ℚ_[p] K),norm_algebraMap,norm_one,mul_one,Padic.norm_p,one_div]
  obtain ⟨C,D,T,hC,hD,hT,e⟩ := jetManyFrames_triangle hq hc hx hu hv
    ((traceTransportBall K).subtype.comp R.val.toRingHom) hf inj hp hπ J₀ Z Z'
    ((transportVertical c • H).map α) z z' s coordz coordz' coord
  rw [transport_vertical_curve H c α] at hC hD
  exact ⟨C,D,T,TransportLineIntrinsic.unshift (α c) hC,TransportLineIntrinsic.unshift (α c) hD,
    TransportLineIntrinsic.unshift (α c) hT,e⟩
#print axioms transport_line_triangle
end Q484.Crystal
