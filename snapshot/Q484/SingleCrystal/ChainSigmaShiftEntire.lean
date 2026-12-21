import Q484.SingleCrystal.ChainSigmaShift
import Q484.SingleCrystal.ChainSigmaHalf
import Q484.SingleCrystal.ChainSigmaOdd

namespace Q484.Height.FW
open Q484.Crystal Q484.JointCrystal
set_option maxHeartbeats 1200000

private theorem sigmaShiftRatio {f g : ℂ → ℂ} {c z : ℂ}
    (hf : HasDerivAt f (c * f z) z) (hg : HasDerivAt g (c * g z) z) (hn : g z ≠ 0) :
    HasDerivAt (fun x => f x / g x) 0 z := by
  have h := hf.div hg hn
  rw [show c * f z * g z - f z * (c * g z) = 0 by ring,zero_div] at h
  exact h

theorem chainSigmaShiftEntire (p : PeriodPair) (S : ℂ → ℂ)
    (diff : Differentiable ℂ S) (odd : ∀ z, S (-z) = -S z)
    (zeros : ∀ z, S z = 0 ↔ z ∈ p.lattice)
    (ratio : ∀ z ∉ p.lattice, tracePeriodZeta p z = deriv S z / S z)
    (ω : ℂ) (hω : 2 * ω = p.ω₁ ∨ 2 * ω = p.ω₂) (z : ℂ) :
    S (z+2*ω) = -Complex.exp (2*tracePeriodZeta p ω*(z+ω)) * S z := by
  obtain ⟨half,ha⟩ := chainSigmaHalf p ω hω
  by_cases hz : z ∈ p.lattice
  · rw [(zeros z).mpr hz,(zeros _).mpr (p.lattice.add_mem hz ha),mul_zero]
  let c := 2 * tracePeriodZeta p ω
  let f := fun x => S (x + 2*ω)
  let g := fun x => Complex.exp (c*(x+ω)) * S x
  have ne (x : ℂ) (hx : x ∉ p.lattice) : S x ≠ 0 := mt (zeros x).mp hx
  have ng (x : ℂ) (hx : x ∉ p.lattice) : g x ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (ne x hx)
  have dS (x : ℂ) (hx : x ∉ p.lattice) :
      HasDerivAt S (tracePeriodZeta p x * S x) x := by
    rw [(eq_div_iff (ne x hx)).mp (ratio x hx)]
    exact (diff x).hasDerivAt
  have dr (x : ℂ) (hx : x ∉ p.lattice) :
      HasDerivAt (fun y => f y / g y) 0 x := by
    have hxa : x + 2*ω ∉ p.lattice := fun h => hx (by simpa using p.lattice.sub_mem h ha)
    apply sigmaShiftRatio (c := tracePeriodZeta p x + c) _ _ (ng x hx)
    · have h := (dS _ hxa).comp x ((hasDerivAt_id' x).add_const (2*ω))
      rw [mul_one,chainSigmaShiftDouble p (fun y _ => chainSigmaOdd p y) ω half ha x hx] at h
      exact h
    · have h := ((((hasDerivAt_id' x).add_const ω).const_mul c).cexp).mul (dS x hx)
      unfold g
      convert h using 1 <;> ring
  have hn : -ω ∉ p.lattice := fun h => half (by simpa using p.lattice.neg_mem h)
  have eq := p.isClosed_lattice.isOpen_compl.is_const_of_deriv_eq_zero
    (trace_period_connected p) (f := fun y => f y / g y)
    (fun x hx => (dr x hx).differentiableAt.differentiableWithinAt)
    (fun {x} hx => (dr x hx).deriv) (x := z) (y := -ω) hz hn
  have val : f (-ω) / g (-ω) = -1 := by
    apply (div_eq_iff (ng _ hn)).mpr
    simp [f,g,show -ω+2*ω = ω by ring,odd]
  have e := (div_eq_iff (ng z hz)).mp (eq.trans val)
  change f z = -Complex.exp (c*(z+ω)) * S z
  rw [e]
  unfold g
  ring

#print axioms chainSigmaShiftEntire
end Q484.Height.FW
