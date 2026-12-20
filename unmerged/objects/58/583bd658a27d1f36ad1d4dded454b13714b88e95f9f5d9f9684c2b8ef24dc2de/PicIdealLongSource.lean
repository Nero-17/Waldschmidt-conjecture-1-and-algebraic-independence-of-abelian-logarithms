import Q484.HeightFull.PicIdealShortAddition
import Q484.HeightFull.PicIdealLongDifferential
import Q484.HeightFull.PicIdealLongPrimitive

namespace Q484.Height
open Filter Topology Q484.Signed
open scoped Classical
set_option maxHeartbeats 2400000
local instance picLongPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem rankLongFromShortAtZero (addition : ∀ (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes),
    W.Δ ≠ 0 → letI := rankProjectiveTopology W p
    ContinuousAt (fun z : bernardiFibre W p × bernardiFibre W p => z.1 + z.2) 0)
    (short : rankShortAdditionSource) : rankLongSource := by
  intro W p hW
  letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
  intro t w hw hz he
  obtain ⟨S,⟨d⟩⟩ := bernardi_chart_exists W
  let D := bernardiChartMap (algebraMap ℚ ℚ_[p.val]) d
  obtain ⟨L,hl,h0,hd,matchT⟩ :=
    picIdealLongPrimitive (W.a₁ : ℚ_[p.val]) W.a₂ W.a₃ W.a₄ W.a₆ w hw hz he D
      (by simp only [bernardiCurve,WeierstrassCurve.map,WeierstrassCurve.b₂,map_div₀,map_intCast,map_ofNat]
          push_cast; ring)
      (by simp only [bernardiCurve,WeierstrassCurve.map,WeierstrassCurve.b₄,map_div₀,map_intCast,map_ofNat]
          push_cast; ring)
      (by simp only [bernardiCurve,WeierstrassCurve.map,WeierstrassCurve.b₆,map_div₀,map_intCast,map_ofNat]
          push_cast; ring)
  refine ⟨L,hl,h0,?_,picIdealLongDifferential (W.map (Int.castRingHom ℚ_[p.val])) w L hw hz he hd,?_⟩
  · simpa [hz] using hd.self_of_nhds

  let r := fun A => -(bernardiActualY W p.val A)⁻¹
  obtain ⟨x,y,z,cx,cy,cz,hx,hy,hz',lift⟩ := rankAnalyticLift W (fun _ => rfl) p
  have origin := bernardi_actual_topology W p.val x y z cx cy cz hx hy hz' lift
  have tt : Tendsto t (𝓝 0) (𝓝 0) := by simpa only [neg_zero] using origin.2.1.neg
  have tr : Tendsto r (𝓝 0) (𝓝 0) := by simpa only [neg_zero] using origin.2.2.neg
  have tw : Tendsto w (𝓝 0) (𝓝 0) := by simpa only [hz] using hw.continuousAt.tendsto
  let E := W.map (Int.castRingHom ℚ_[p.val])
  obtain ⟨root,_,_,_,uniq⟩ := rankParamRoot E
  have eq : ∀ᶠ A in 𝓝 0, L (t A) = bernardiActualLog W p.val d A := by
    filter_upwards [tt.eventually matchT,tt.eventually he,(tt.prodMk_nhds tr).eventually uniq,
      (tt.prodMk_nhds (tw.comp tt)).eventually uniq] with A hm ha hr ha'
    have er : root (t A) = r A := hr (rankParamPoint W p A)
    have ew : root (t A) = w (t A) := ha' (show w (t A) = rankParamCubic E (t A) (w (t A)) by
      refine ha.trans ?_
      <;> simp only [E,rankParamCubic,WeierstrassCurve.Affine.map,WeierstrassCurve.map,Int.coe_castRingHom]
      <;> ring)
    rw [ew.symm.trans er] at hm
    simpa only [bernardiActualLog,bernardiProjectiveT,t,r,D,mul_neg,← neg_add,neg_div,
      sub_eq_add_neg,neg_neg] using hm
  have f : Tendsto (fun z : bernardiFibre W p × bernardiFibre W p => z.1) (𝓝 0) (𝓝 0) :=
    continuous_fst.tendsto _
  have g : Tendsto (fun z : bernardiFibre W p × bernardiFibre W p => z.2) (𝓝 0) (𝓝 0) :=
    continuous_snd.tendsto _
  have s : Tendsto (fun z : bernardiFibre W p × bernardiFibre W p => z.1 + z.2) (𝓝 0) (𝓝 0) := by
    simpa only [Prod.fst_zero,Prod.snd_zero,zero_add] using (addition W p hW).tendsto
  filter_upwards [s.eventually eq,f.eventually eq,g.eventually eq,short W p hW d] with z h hx' hy' hadd
  exact h.trans (hadd.trans (congrArg₂ (· + ·) hx'.symm hy'.symm))

theorem rankLongFromShort (addition : rankAdditionSource)
    (short : rankShortAdditionSource) : rankLongSource :=
  rankLongFromShortAtZero (fun W p hW => by
    letI := rankProjectiveTopology W p
    exact (addition W p hW).continuousAt) short

#print axioms rankLongFromShortAtZero
#print axioms rankLongFromShort
end Q484.Height



