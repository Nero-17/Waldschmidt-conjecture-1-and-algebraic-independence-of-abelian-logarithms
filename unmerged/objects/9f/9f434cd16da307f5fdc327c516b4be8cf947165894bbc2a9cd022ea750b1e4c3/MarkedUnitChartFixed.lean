import Q484.HeightFull.MarkedUnitChartRigid
import Q484.HeightFull.MarkedUnitGoodDense
namespace Q484.Height.MarkedUnit
open Filter Topology
variable {G A : Type} [AddCommGroup G] [AddCommGroup A]

theorem chartRigidFixed {Λ η : ℤ × ℤ →+ ℂ} {S : ℂ → ℂ} (h : SigmaPeriods S Λ η)
    (fund : ∃ K : Set ℂ, IsCompact K ∧ ∀ w, ∃ z ∈ K, ∃ a, w = z + Λ a)
    (i : Additive ℂˣ →+ G) (inj : Function.Injective i)
    (p : G →+ A) (ker : ∀ a, p a = 0 → ∃ c, i c = a)
    (u : ℂ →+ A) (b : ℂ → G) (pb : ∀ z, p (b z) = u z)
    (v q : ℂ) (hv : S v ≠ 0) (hq : S q ≠ 0) (hvq : S (v+q) ≠ 0)
    (period : ∀ z a, b (z+Λ a) = b z)
    (R : G → ℂ) (read : ∀ m : ℂˣ, R (i (Additive.ofMul m)) = m)
    (r : ℂ → ℂ → G) (pr : ∀ x z, p (r x z) = u z)
    (zero : r 0 0 = 0) (atv : r v v = b v)
    (smooth : ∀ x, AnalyticAt ℂ (fun z => R (r x z + b v - r (x+v) (z+v))) x)
    (U : ℂ → ℂ → ℂ) (an : ∀ x, AnalyticAt ℂ (U x) x) (nz : ∀ x, U x x ≠ 0)
    (axis : U 0 0 = S q)
    (change : ∀ x, ∀ᶠ z in 𝓝 x, S z ≠ 0 → S (z+q) ≠ 0 →
       ∃ l : ℂˣ, b z = r x z + i (Additive.ofMul l) ∧ (l : ℂ) * S (z+q) = U x z * S z) :
    ∀ z, sigmaRawNum S z v q ≠ 0 → sigmaRawDen S z v q ≠ 0 →
      R (b z + b v - b (z+v)) = sigmaRawNum S z v q / sigmaRawDen S z v q := by
  choose y hy using fun z => ker (b z + b v - b (z+v)) (by rw [map_sub,map_add,pb,pb,pb,map_add,sub_self])
  have loc (x : ℂ) := fun z => ker (r x z + b v - r (x+v) (z+v))
    (by rw [map_sub,map_add,pr,pb,pr,map_add,sub_self])
  choose c hc using loc
  have eq (x z : ℂ) : R (r x z + b v - r (x+v) (z+v)) = (c x z).toMul := by
    rw [← hc]
    exact read _
  have main := chartRigid h fund i inj b v q (fun z => (y z).toMul) hv hq
    (h.raw_good_dense v q hv hq hvq) period (fun z _ _ => (hy z).symm)
  have localData : ∀ x : ℂ, (fun z => R (r x z + b v - r (x+v) (z+v))) =
      (fun z => ((c x z).toMul : ℂ)) := fun x => funext (eq x)
  suffices ans : ∀ z, sigmaRawNum S z v q ≠ 0 → sigmaRawDen S z v q ≠ 0 →
      ((y z).toMul : ℂ) = sigmaRawNum S z v q / sigmaRawDen S z v q by
    intro z hn hd
    rw [← hy,← ans z hn hd]
    exact read _
  apply main
  intro x
  have add : AnalyticAt ℂ (fun t : ℂ => t+v) x := analyticAt_id.add analyticAt_const
  refine ⟨r x,fun z => r (x+v) (z+v),U x,fun z => U (x+v) (z+v),
    fun z => (c x z).toMul,an x,(an (x+v)).comp (f := fun t : ℂ => t+v) add,?_,nz (x+v),?_,?_⟩
  · rw [← localData]
    exact smooth x
  · intro e
    subst x
    rw [← eq,zero,zero_add,zero_add,atv,sub_self]
    obtain ⟨l,hl,hm⟩ := (change v).self_of_nhds hv hvq
    rw [atv] at hl
    have hid : i (Additive.ofMul l) = 0 := add_left_cancel (hl.symm.trans (add_zero _).symm)
    have one : l = 1 := congrArg Additive.toMul (inj (hid.trans (map_zero i).symm))
    rw [one,Units.val_one,one_mul] at hm
    exact ⟨by simpa using read 1,axis,by simpa using hm.symm⟩
  filter_upwards [change x,add.continuousAt.eventually (change (x+v))] with z a d hn hd
  simp only [sigmaRawNum,sigmaRawDen,ne_eq,mul_eq_zero,not_or] at hn hd
  obtain ⟨l,hl,hl'⟩ := a hn.1.1.1 hd.1.1
  obtain ⟨m,hm,hm'⟩ := d hd.2 hn.2
  exact ⟨l,m,hl,hm,(hc x z).symm,hl',hm'⟩
#print axioms chartRigidFixed
end Q484.Height.MarkedUnit



