import Q484.HeightFull.RankStandardParamEquation
import Q484.HeightFull.RankStandardPrimitiveTransport

namespace Q484.Height
open Filter Topology
open scoped Classical

local instance rankStandardPrimitivePrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Transport the invariant primitive and local addition identity of the
integral long Weierstrass equation to the completed square over ℚₚ. -/
theorem rankStandardPrimitive (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [TopologicalSpace (bernardiFibre W p)] [IsTopologicalAddGroup (bernardiFibre W p)]
    (origin : BernardiOrigin W p.val)
    (u : ℚ_[p.val] → bernardiFibre W p) (w L : ℚ_[p.val] → ℚ_[p.val])
    (param :
      let t := fun A => -(bernardiActualX W p.val A / bernardiActualY W p.val A)
      Tendsto u (𝓝 0) (𝓝 0) ∧ (∀ᶠ A in 𝓝 0, u (t A) = A) ∧
      (∀ᶠ z in 𝓝 0, t (u z) = z) ∧
      (∀ᶠ z in 𝓝 0, w z = -(bernardiActualY W p.val (u z))⁻¹) ∧
      AnalyticAt ℚ_[p.val] w 0 ∧ w 0 = 0)
    (standard :
      let t := fun A => -(bernardiActualX W p.val A / bernardiActualY W p.val A)
      AnalyticAt ℚ_[p.val] L 0 ∧ L 0 = 0 ∧
      (∀ᶠ z in 𝓝 0, deriv L z * (1-(W.a₁ : ℚ_[p.val])*z-(W.a₂ : ℚ_[p.val])*z^2-
        2*(W.a₃ : ℚ_[p.val])*w z-2*(W.a₄ : ℚ_[p.val])*z*w z-3*(W.a₆ : ℚ_[p.val])*(w z)^2) = 1) ∧
      (∀ᶠ z : bernardiFibre W p × bernardiFibre W p in 𝓝 0,
        L (t (z.1 + z.2)) = L (t z.1) + L (t z.2))) :
    ∃ log root : ℚ_[p.val] → ℚ_[p.val],
      let E := (bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])
      let T := fun A => bernardiProjectiveT W p.val (bernardiActualX W p.val A)
        (bernardiActualY W p.val A)
      AnalyticAt ℚ_[p.val] log 0 ∧ log 0 = 0 ∧ Tendsto root (𝓝 0) (𝓝 0) ∧
      (∀ᶠ t in 𝓝 0, root t = t^3 + E.a₂*t^2*root t + E.a₄*t*root t^2 + E.a₆*root t^3) ∧
      (∀ᶠ t in 𝓝 0, deriv log t * (1-E.a₂*t^2-2*E.a₄*t*root t-3*E.a₆*(root t)^2) = 1) ∧
      (∀ᶠ z : bernardiFibre W p × bernardiFibre W p in 𝓝 0,
        log (T (z.1 + z.2)) = log (T z.1) + log (T z.2)) := by
  have he := rankParamEquation W p u w param origin
  obtain ⟨_,hu,_,wy,hw,hw0⟩ := param
  obtain ⟨hl,hz,hd,add⟩ := standard
  obtain ⟨log,root,al,h0,tr,hr,hdr,hlog⟩ :=
    rankPrimitiveTransport _ _ _ _ _ w L hw hw0 he hl hz hd
  refine ⟨log,root,al,h0,tr,?_,?_,?_⟩
  · simp only [bernardiCurve,WeierstrassCurve.map,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,map_div₀,map_intCast,map_ofNat]
    push_cast
    rw [add_comm (2*(W.a₄ : ℚ_[p.val]))]
    exact hr
  · simp only [bernardiCurve,WeierstrassCurve.map,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,map_div₀,map_intCast,map_ofNat]
    push_cast
    rw [add_comm (2*(W.a₄ : ℚ_[p.val]))]
    exact hdr
  · let t := fun A => -(bernardiActualX W p.val A / bernardiActualY W p.val A)
    let T := fun A => bernardiProjectiveT W p.val (bernardiActualX W p.val A)
        (bernardiActualY W p.val A)
    have ct : Tendsto t (𝓝 0) (𝓝 0) := by simpa using origin.2.1.neg
    have eq : ∀ᶠ A in 𝓝 0, log (T A) = L (t A) := by
      filter_upwards [ct.eventually hlog,ct.eventually wy,hu] with A ha hb hc
      rw [hc] at hb
      rw [hb] at ha
      simpa only [T,bernardiProjectiveT,t,mul_neg,← neg_add,neg_div,sub_eq_add_neg,neg_neg] using ha
    have f : Tendsto (fun z : bernardiFibre W p × bernardiFibre W p => z.1) (𝓝 0) (𝓝 0) :=
      continuous_fst.tendsto _
    have g : Tendsto (fun z : bernardiFibre W p × bernardiFibre W p => z.2) (𝓝 0) (𝓝 0) :=
      continuous_snd.tendsto _
    have s := f.add g
    rw [zero_add] at s
    filter_upwards [s.eventually eq,f.eventually eq,g.eventually eq,add] with z h hx hy h'
    exact h.trans (h'.trans (congrArg₂ (· + ·) hx.symm hy.symm))

end Q484.Height
#print axioms Q484.Height.rankStandardPrimitive
