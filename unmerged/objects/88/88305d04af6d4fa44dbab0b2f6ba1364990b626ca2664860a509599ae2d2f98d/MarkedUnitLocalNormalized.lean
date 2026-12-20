import Q484.HeightFull.MarkedUnitLocalCross
namespace Q484.Height.MarkedUnit
open Filter Topology
variable {G : Type} [AddCommGroup G]

theorem localRatioNormalized {S : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ η)
    (i : Additive ℂˣ →+ G) (inj : Function.Injective i)
    (b r r' : ℂ → G) (n d U W : ℂ → ℂ) (c : ℂ → ℂˣ) (v q x : ℂ)
    (hv : S v ≠ 0) (hq : S q ≠ 0) (hvq : S (v+q) ≠ 0)
    (hn : ContinuousAt n x) (hd : ContinuousAt d x)
    (hu : AnalyticAt ℂ U x) (hw : AnalyticAt ℂ W x)
    (hc : AnalyticAt ℂ (fun z => (c z : ℂ)) x)
    (un : U x ≠ 0) (wn : W x ≠ 0)
    (norm : x = 0 → (c x : ℂ) = 1 ∧ U x = S q ∧ W x * S v = S (v+q))
    (law : ∀ᶠ z in 𝓝[≠] x, ∃ l m y : ℂˣ,
      b z = r z + i (Additive.ofMul l) ∧
      b (z+v) = r' z + i (Additive.ofMul m) ∧
      r z + b v - r' z = i (Additive.ofMul (c z)) ∧
      b z + b v - b (z+v) = i (Additive.ofMul y) ∧
      (l : ℂ) * S (z+q) = U z * S z ∧
      (m : ℂ) * S (z+v+q) = W z * S (z+v) ∧ n z = d z * y) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H x ∧ H x ≠ 0 ∧ (x = 0 → H x = 1) ∧ ∀ᶠ z in 𝓝 x,
      n z * sigmaRawDen S z v q = H z * (d z * sigmaRawNum S z v q) := by
  let H := fun z => (c z : ℂ) * U z * S (v+q) / (W z * S v * S q)
  have ha : AnalyticAt ℂ H x :=
    ((hc.mul hu).mul analyticAt_const).div ((hw.mul analyticAt_const).mul analyticAt_const)
      (mul_ne_zero (mul_ne_zero wn hv) hq)
  refine ⟨H,ha,div_ne_zero (mul_ne_zero (mul_ne_zero (c x).ne_zero un) hvq)
    (mul_ne_zero (mul_ne_zero wn hv) hq),?_,?_⟩
  · intro e
    obtain ⟨a,b,f⟩ := norm e
    unfold H
    rw [a,b,f,one_mul,mul_comm (S q),div_self (mul_ne_zero hvq hq)]
  have ev : ∀ᶠ z in 𝓝[≠] x, n z * sigmaRawDen S z v q = H z * (d z * sigmaRawNum S z v q) := by
    filter_upwards [law,(hw.continuousAt.eventually_ne wn).filter_mono nhdsWithin_le_nhds] with z hz wz
    obtain ⟨l,m,y,l₀,m₀,c₀,y₀,hl,hm,hy⟩ := hz
    exact localRatioCross v q z _ _ _ _ l m (c z) y hv hq wz
      (localRatioChart i inj _ _ _ _ _ l m (c z) y l₀ m₀ c₀ y₀) hl hm hy
  have hs := h.diff.continuous
  have nd : ContinuousAt (fun z => n z * sigmaRawDen S z v q) x := by
    unfold sigmaRawDen
    fun_prop
  have dn : ContinuousAt (fun z => H z * (d z * sigmaRawNum S z v q)) x := by
    have hH := ha.continuousAt
    unfold sigmaRawNum
    fun_prop
  have same := tendsto_nhds_unique_of_eventuallyEq nd.continuousWithinAt
    dn.continuousWithinAt (show (fun z => n z * sigmaRawDen S z v q) =ᶠ[𝓝[≠] x]
      (fun z => H z * (d z * sigmaRawNum S z v q)) from ev)
  exact (eventually_nhdsWithin_iff.mp ev).mono fun z hz => by
    by_cases e : z = x
    · subst z; exact same
    · exact hz e
#print axioms localRatioNormalized
end Q484.Height.MarkedUnit

