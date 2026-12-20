import Q484.HeightFull.MarkedUnitGoodRigid
import Q484.HeightFull.MarkedUnitLocalCross
namespace Q484.Height.MarkedUnit
open Filter Topology
variable {G : Type} [AddCommGroup G]

theorem chartRigid {Λ η : ℤ × ℤ →+ ℂ} {S : ℂ → ℂ} (h : SigmaPeriods S Λ η)
    (fund : ∃ K : Set ℂ, IsCompact K ∧ ∀ w, ∃ z ∈ K, ∃ a, w = z + Λ a)
    (i : Additive ℂˣ →+ G) (inj : Function.Injective i)
    (b : ℂ → G) (v q : ℂ) (y : ℂ → ℂˣ)
    (hv : S v ≠ 0) (hq : S q ≠ 0)
    (dense : Dense {z | sigmaRawNum S z v q ≠ 0 ∧ sigmaRawDen S z v q ≠ 0})
    (period : ∀ z a, b (z+Λ a) = b z)
    (prod : ∀ z, sigmaRawNum S z v q ≠ 0 → sigmaRawDen S z v q ≠ 0 →
      b z + b v - b (z+v) = i (Additive.ofMul (y z)))
    (loc : ∀ x : ℂ, ∃ (r r' : ℂ → G) (U W : ℂ → ℂ) (c : ℂ → ℂˣ),
      AnalyticAt ℂ U x ∧ AnalyticAt ℂ W x ∧ AnalyticAt ℂ (fun z => (c z : ℂ)) x ∧
      W x ≠ 0 ∧ (x = 0 → (c x : ℂ) = 1 ∧ U x = S q ∧ W x * S v = S (v+q)) ∧
      ∀ᶠ z in 𝓝 x, sigmaRawNum S z v q ≠ 0 → sigmaRawDen S z v q ≠ 0 →
        ∃ l m : ℂˣ, b z = r z + i (Additive.ofMul l) ∧
          b (z+v) = r' z + i (Additive.ofMul m) ∧
          r z + b v - r' z = i (Additive.ofMul (c z)) ∧
          (l : ℂ) * S (z+q) = U z * S z ∧
          (m : ℂ) * S (z+v+q) = W z * S (z+v)) :
    ∀ z, sigmaRawNum S z v q ≠ 0 → sigmaRawDen S z v q ≠ 0 →
      (y z : ℂ) = sigmaRawNum S z v q / sigmaRawDen S z v q := by
  let good := {z | sigmaRawNum S z v q ≠ 0 ∧ sigmaRawDen S z v q ≠ 0}
  have shift (z : ℂ) (hz : z ∈ good) (a : ℤ × ℤ) : z + Λ a ∈ good := by
    obtain ⟨k,hk,e,f⟩ := h.raw_period z v q a
    exact ⟨e.symm ▸ mul_ne_zero hk hz.1,f.symm ▸ mul_ne_zero hk hz.2⟩
  let Y := fun z => (y z : ℂ) * sigmaRawDen S z v q / sigmaRawNum S z v q
  have per (z : ℂ) (hz : z ∈ good) (a : ℤ × ℤ) : Y (z+Λ a) = Y z := by
    have hs := shift z hz a
    have eq := prod _ hs.1 hs.2
    rw [period,add_right_comm z (Λ a) v,period,prod z hz.1 hz.2] at eq
    have ey : y z = y (z+Λ a) := congrArg Additive.toMul (inj eq)
    obtain ⟨k,hk,e,f⟩ := h.raw_period z v q a
    unfold Y
    rw [← ey,e,f,mul_left_comm,mul_div_mul_left _ _ hk]
  have localH : ∀ x, ∃ H : ℂ → ℂ, AnalyticAt ℂ H x ∧ (x = 0 → H x = 1) ∧
      ∀ᶠ z in 𝓝 x, z ∈ good → Y z = H z := by
    intro x
    obtain ⟨r,r',U,W,c,hu,hw,hc,wn,norm,law⟩ := loc x
    let H := fun z => (c z : ℂ) * U z * S (v+q) / (W z * S v * S q)
    have ha : AnalyticAt ℂ H x :=
      ((hc.mul hu).mul analyticAt_const).div ((hw.mul analyticAt_const).mul analyticAt_const)
        (mul_ne_zero (mul_ne_zero wn hv) hq)
    refine ⟨H,ha,?_,?_⟩
    · intro e
      obtain ⟨a,b₀,f⟩ := norm e
      unfold H
      rw [a,b₀,one_mul,mul_comm (S q),← f,div_self (mul_ne_zero (mul_ne_zero wn hv) hq)]
    filter_upwards [law,hw.continuousAt.eventually_ne wn] with z hz wz hg
    obtain ⟨l,m,l₀,m₀,c₀,hl,hm⟩ := hz hg.1 hg.2
    apply (div_eq_iff hg.1).mpr
    simpa only [one_mul] using localRatioCross v q z (y z) 1 (U z) (W z) l m (c z) (y z)
      hv hq wz (localRatioChart i inj _ _ _ _ _ l m (c z) (y z) l₀ m₀ c₀
        (prod _ hg.1 hg.2)) hl hm (one_mul _).symm
  intro z hn hd
  have he := goodRigid fund good dense shift Y per localH z ⟨hn,hd⟩
  exact (eq_div_iff hd).mpr (((div_eq_iff hn).mp he).trans (one_mul _))
#print axioms chartRigid
end Q484.Height.MarkedUnit
