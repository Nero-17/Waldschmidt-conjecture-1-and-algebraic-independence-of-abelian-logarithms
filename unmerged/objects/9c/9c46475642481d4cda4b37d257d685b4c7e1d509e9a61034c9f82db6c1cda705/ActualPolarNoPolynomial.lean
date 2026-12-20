import Q484.HeightFull.ActualPolarOverlap
import Q484.HeightFull.VectorChordAnalytic

namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid Q484.Crystal Filter Topology
set_option maxHeartbeats 1100000

theorem actualPolarNoPolynomial {A : Type} [AddCommGroup A]
    {S X Y ζ g : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S Λ η) (d : SlopeDisc S g X Y ζ ⊤)
    (L : PeriodPair) (u : ℂ →+ A) (zeroes : ∀ z, S z = 0 ↔ u z = 0)
    (lat : ∀ z, u z = 0 ↔ z ∈ L.lattice)
    (period : ∀ z, z ∈ L.lattice ↔ ∃ v, Λ v = z)
    (a b : ℤ × ℤ) (leg : Λ a * η b ≠ Λ b * η a)
    (x y : A → ℂ) (aff : ∀ z, S z ≠ 0 → x (u z) = X z ∧ y (u z) = Y z / 2)
    (P : MvPolynomial (Fin 2) ℂ) (Q : MvPolynomial (Fin 3) ℂ) (a₄ a₆ : ℂ)
    (near : ∀ z, S z ≠ 0 → Y z ≠ 0 →
      let s := -2 * X z / Y z
      let t := -2 / Y z
      1-a₄*s*t-a₆*t^2 ≠ 0 →
        (MvPolynomial.aeval ![s,t,(1-a₄*s*t-a₆*t^2)⁻¹] Q -
          MvPolynomial.aeval ![X z,Y z / 2] P) * s = 1) : False := by
  classical
  let v := fun r => MvPolynomial.aeval ![x r,y r] P
  let w := fun r =>
    if r = 0 then MvPolynomial.aeval ![(0:ℂ),0,1] Q else
      let s := -2 * x r / (2*y r)
      let t := -2 / (2*y r)
      MvPolynomial.aeval ![s,t,(1-a₄*s*t-a₆*t^2)⁻¹] Q
  have hv (z) (hz : S z ≠ 0) : v (u z) = MvPolynomial.aeval ![X z,Y z / 2] P := by
    unfold v
    rw [(aff z hz).1,(aff z hz).2]
  refine actualPolarOverlap h d L u zeroes lat period a b leg v w P Q a₄ a₆ hv
    (by simp [w]) ?_
  intro z hz hy s t hn
  have hw : w (u z) = MvPolynomial.aeval ![s,t,(1-a₄*s*t-a₆*t^2)⁻¹] Q := by
    unfold w
    rw [if_neg (mt (zeroes z).mpr hz),(aff z hz).1,(aff z hz).2,
      show 2 * (Y z / 2) = Y z by ring]
  exact ⟨hw,by rw [hw,hv z hz]; exact near z hz hy hn⟩

#print axioms actualPolarNoPolynomial
end Q484.HeightFull
