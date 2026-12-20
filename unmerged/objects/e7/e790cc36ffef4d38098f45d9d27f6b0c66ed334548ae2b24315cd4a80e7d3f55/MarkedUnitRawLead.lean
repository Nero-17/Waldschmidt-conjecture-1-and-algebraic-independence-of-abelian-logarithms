import Q484.HeightFull.MarkedUnitRawRigid
namespace Q484.Height.MarkedUnit
open Filter Topology

theorem rawLead {Λ η : ℤ × ℤ →+ ℂ} {S : ℂ → ℂ} (h : SigmaPeriods S Λ η)
    (v q : ℂ) (n d : ℂ → ℂ)
    (hv : S v ≠ 0) (hq : S q ≠ 0) (hvq : S (v+q) ≠ 0)
    (hd : d 0 ≠ 0) (diff : DifferentiableAt ℂ d 0)
    (hn : n 0 = 0) (axis : HasDerivAt n (d 0) 0) :
    ∃ c : ℂ, c ≠ 0 ∧
      HasDerivAt (fun z => n z * sigmaRawDen S z v q) c 0 ∧
      HasDerivAt (fun z => d z * sigmaRawNum S z v q) c 0 := by
  have hs := h.diff
  have den : DifferentiableAt ℂ (fun z => sigmaRawDen S z v q) 0 := by
    unfold sigmaRawDen
    fun_prop
  have sh : DifferentiableAt ℂ (fun z => S (z+v+q)) 0 := by fun_prop
  have hz : HasDerivAt S 1 0 := by simpa only [h.one] using (h.diff 0).hasDerivAt
  have num := ((hz.mul_const (S v)).mul_const (S q)).mul sh.hasDerivAt
  refine ⟨d 0 * (S q * S (v+q) * S v),mul_ne_zero hd (mul_ne_zero (mul_ne_zero hq hvq) hv),?_,?_⟩
  · simpa only [Pi.mul_def,hn,zero_mul,add_zero,sigmaRawDen,zero_add] using axis.mul den.hasDerivAt
  · have e := diff.hasDerivAt.mul num
    simp only [Pi.mul_def,h.zero,zero_mul,add_zero,zero_add,one_mul,mul_zero] at e
    convert e using 1
    · funext z; unfold sigmaRawNum; ring
    · ring
#print axioms rawLead
end Q484.Height.MarkedUnit

