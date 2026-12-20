import Q484.HeightFull.ActualPolarTransition
import Q484.HeightFull.VectorChordAnalytic

namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid Q484.Crystal Filter Topology
set_option maxHeartbeats 1100000

theorem actualPolarOverlap {A : Type} [AddCommGroup A]
    {S X Y ζ g : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S Λ η) (d : SlopeDisc S g X Y ζ ⊤)
    (L : PeriodPair) (u : ℂ →+ A) (zeroes : ∀ z, S z = 0 ↔ u z = 0)
    (lat : ∀ z, u z = 0 ↔ z ∈ L.lattice)
    (period : ∀ z, z ∈ L.lattice ↔ ∃ v, Λ v = z)
    (a b : ℤ × ℤ) (leg : Λ a * η b ≠ Λ b * η a)
    (v w : A → ℂ) (P : MvPolynomial (Fin 2) ℂ) (Q : MvPolynomial (Fin 3) ℂ)
    (a₄ a₆ : ℂ)
    (aff : ∀ z, S z ≠ 0 → v (u z) = MvPolynomial.aeval ![X z,Y z / 2] P)
    (orig : w (u 0) = MvPolynomial.aeval ![(0:ℂ),0,1] Q)
    (near : ∀ z, S z ≠ 0 → Y z ≠ 0 →
      let s := -2 * X z / Y z
      let t := -2 / Y z
      1-a₄*s*t-a₆*t^2 ≠ 0 → w (u z) = MvPolynomial.aeval ![s,t,(1-a₄*s*t-a₆*t^2)⁻¹] Q ∧
      (w (u z) - v (u z)) * s = 1) : False := by
  refine actualPolarTransition h d L u zeroes lat period a b leg v w P Q a₄ a₆ aff orig ?_
  obtain ⟨x,y,hx,hy,x₀,y₀,ev⟩ := vectorChordInfinity d h.simple
  let H := fun z => 1-a₄*(-2*x z)*(-2*y z)-a₆*(-2*y z)^2
  have hc : ContinuousAt H 0 := by
    have cx := hx.continuousAt
    have cy := hy.continuousAt
    unfold H
    fun_prop
  have hn : H 0 ≠ 0 := by simp [H,x₀,y₀]
  filter_upwards [ev, (hc.eventually_ne hn).filter_mono nhdsWithin_le_nhds,
      (hasDerivAt_iff_tendsto_slope.mp d.one).eventually_ne one_ne_zero] with z he hh hz
  have nz : S z ≠ 0 := by
    intro e
    exact hz (by simp [slope_def_field,d.zero,e])
  apply near z nz he.1
  simpa only [H,he.2.1,he.2.2,← mul_div_assoc,mul_one] using hh

#print axioms actualPolarOverlap
end Q484.HeightFull
