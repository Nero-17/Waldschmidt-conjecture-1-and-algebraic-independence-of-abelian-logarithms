import Q484.HeightFull.ActionArchOdd
import Q484.HeightFull.ActionArchZeta
import Q484.Crystal.TracePeriodPrimitive
namespace Q484.HeightFull
open Filter Topology Q484.Crystal

/-- The classical sigma formulas for the full lattice of a period pair.
The zeta function is the lattice series, whose derivative is proved separately. -/
def ActionArchSigma : Prop :=
  ∀ p : PeriodPair, ∃ S : ℂ → ℂ, Differentiable ℂ S ∧ (∀ z, S (-z) = -S z) ∧
    Tendsto (fun z => S z / z) (𝓝[≠] 0) (𝓝 1) ∧ (∀ z, S z = 0 ↔ z ∈ p.lattice) ∧
    (∀ z ∉ p.lattice, tracePeriodZeta p z = deriv S z / S z) ∧
    ∀ ω : ℂ, 2 * ω = p.ω₁ ∨ 2 * ω = p.ω₂ →
      ∀ z, S (z+2*ω) = -Complex.exp (2*tracePeriodZeta p ω*(z+ω)) * S z

theorem actionArchSigma (sigma : ActionArchSigma) (p : PeriodPair) :
    ∃ (S : ℂ → ℂ) (u v : ℂ), Differentiable ℂ S ∧ deriv S 0 = 1 ∧ deriv (deriv S) 0 = 0 ∧
      (∀ z, S z = 0 ↔ z ∈ p.lattice) ∧
      (∀ z, S (z+p.ω₁) = -Complex.exp (u*(z+p.ω₁/2)) * S z) ∧
      (∀ z, S (z+p.ω₂) = -Complex.exp (v*(z+p.ω₂/2)) * S z) ∧
      ∀ z, S z ≠ 0 → HasDerivAt (fun w => deriv S w / S w) (-p.weierstrassP z) z := by
  obtain ⟨S,diff,odd,lim,zeroes,ratio,shift⟩ := sigma p
  have sh (a : ℂ) (ha : a = p.ω₁ ∨ a = p.ω₂) :
      ∀ z, S (z+a) = -Complex.exp (2*tracePeriodZeta p (a/2)*(z+a/2)) * S z := by
    have mul : 2*(a/2) = a := by ring
    have h := actionArchShift S (a/2) (tracePeriodZeta p (a/2)) (shift _ (by rw [mul]; exact ha))
    rwa [mul] at h
  refine ⟨S,_,_,diff,actionArchOne ((zeroes 0).mpr (zero_mem _)) lim,actionArchOdd diff odd,
    zeroes,sh _ (.inl rfl),sh _ (.inr rfl),?_⟩
  intro z hz
  apply actionArchZeta S (tracePeriodZeta p) p.weierstrassP diff
    (fun w hw => ratio w (mt (zeroes w).mpr hw)) z hz
  exact trace_period_zeta_deriv p z (mt (zeroes z).mpr hz)

#print axioms actionArchSigma
end Q484.HeightFull
