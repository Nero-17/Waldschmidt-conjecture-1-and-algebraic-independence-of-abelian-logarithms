import Q484.HeightFull.RankStandardParamPoint
import Q484.HeightFull.RankStandardParamCone
namespace Q484.Height
open Filter Topology
open scoped Classical
local instance standardPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem rankStandardParam (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [top : ∀ q, TopologicalSpace (bernardiFibre W q)] (hW : W.Δ ≠ 0)
    (topology : ∀ q, top q = rankProjectiveTopology W q) :
    ∃ (u : ℚ_[p.val] → bernardiFibre W p) (w : ℚ_[p.val] → ℚ_[p.val]),
      let t := fun A => -(bernardiActualX W p.val A / bernardiActualY W p.val A)
      Tendsto u (𝓝 0) (𝓝 0) ∧ (∀ᶠ A in 𝓝 0, u (t A) = A) ∧
      (∀ᶠ z in 𝓝 0, t (u z) = z) ∧
      (∀ᶠ z in 𝓝 0, w z = -(bernardiActualY W p.val (u z))⁻¹) ∧
      AnalyticAt ℚ_[p.val] w 0 ∧ w 0 = 0 := by
  let E := W.map (Int.castRingHom ℚ_[p.val])
  let X := bernardiActualX W p.val
  let Y := bernardiActualY W p.val
  let t := fun A => -(X A / Y A)
  let r := fun A => -(Y A)⁻¹
  obtain ⟨w,aw,w0,hw,uniq⟩ := rankParamRoot E
  have hh (z : ℚ_[p.val]) : ∃ A : bernardiFibre W p, w z = rankParamCubic E z (w z) →
      t A = z ∧ r A = w z ∧ (A ≠ 0 → Y A ≠ 0) := by
    by_cases h : w z = rankParamCubic E z (w z)
    · obtain ⟨A,ha⟩ := rankParamReconstruct W p hW z (w z) h
      exact ⟨A,fun _ => ha⟩
    exact ⟨0,fun he => (h he).elim⟩
  choose u hu using hh
  have h : ∀ᶠ z in 𝓝 0, t (u z) = z ∧ r (u z) = w z ∧ (u z ≠ 0 → Y (u z) ≠ 0) :=
    hw.mono hu
  refine ⟨u,w,?_,?_,h.mono fun _ a => a.1,h.mono fun _ a => a.2.1.symm,aw,w0⟩
  · let Y' := fun A : bernardiFibre W p => if A = 0 then (1:ℚ_[p.val]) else Y A
    let Z := fun A : bernardiFibre W p => if A = 0 then (0:ℚ_[p.val]) else 1
    apply rankConeConverge X Y' Z (topology p) 0 (by simp [Y'])
    · filter_upwards [h] with z hz
      by_cases ne : u z = 0
      · simp [Y',ne]
      simpa [Y',ne] using hz.2.2 ne
    · have H : Tendsto (fun z : ℚ_[p.val] => -z) (𝓝 0) (𝓝 (X 0 / Y' 0)) := by
        simpa [X,bernardiActualX] using (tendsto_id : Tendsto (fun z : ℚ_[p.val] => z) (𝓝 0) (𝓝 0)).neg
      apply H.congr'
      filter_upwards [h] with z hz
      have eq := congrArg Neg.neg hz.1.symm
      by_cases ne : u z = 0
      · simpa [t,Y',ne,X,bernardiActualX] using eq
      simpa [t,Y',ne] using eq
    · have H : Tendsto (fun z => -w z) (𝓝 0) (𝓝 (Z 0 / Y' 0)) := by
        simpa [Z,w0] using aw.continuousAt.tendsto.neg
      apply H.congr'
      filter_upwards [h] with z hz
      have eq := congrArg Neg.neg hz.2.1.symm
      by_cases ne : u z = 0
      · simpa [r,Y',Z,ne,Y,bernardiActualY] using eq
      simpa [r,Y',Z,ne,one_div] using eq
  · obtain ⟨x,y,z,cx,cy,cz,hx,hy,hz,lift⟩ := rankAnalyticLift W topology p
    have origin := bernardi_actual_topology W p.val x y z cx cy cz hx hy hz lift
    have tt : Tendsto t (𝓝 0) (𝓝 0) := by simpa only [neg_zero] using origin.2.1.neg
    have tr : Tendsto r (𝓝 0) (𝓝 0) := by simpa only [neg_zero] using origin.2.2.neg
    filter_upwards [tt.eventually h,origin.1,(tt.prodMk_nhds tr).eventually uniq] with A ha ny un
    have e : w (t A) = r A := un (rankParamPoint W p A)
    exact rankParamInj W p _ _ ha.2.2 ny ha.1 (ha.2.1.trans e)

end Q484.Height
#print axioms Q484.Height.rankStandardParam
